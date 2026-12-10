import Vermilion.Metadata
import Vermilion.Types
import Vermilion.Vstd.Rotate
import Vermilion.Vstd.Bytes
-- Deliberately NOT `import Mathlib.Tactic`: the generated modules are
-- re-elaborated by every `vrml_check`, and environment construction scales
-- with the import closure (all of Mathlib.Tactic ≈ several extra seconds
-- per run). Import only what the discharger ladder and typical manual
-- proofs use; `grind`, `omega`, `simp` are core.
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.CasesM
import Mathlib.Tactic.IntervalCases
import Smt

namespace Vermilion

open Lean in
/-- Per-rung heartbeat budget of the `vrml` ladder, in the same "user
units" the ladder always used (each unit is 1000 raw heartbeats; Lean's
default whole-declaration budget is 200 units). The default keeps the
generous interactive tuning; sweep-scale runs (a whole-crate verdict
pass re-judging thousands of obligations) pass a tight profile via
`-Dvermilion.rungBudget=…` (`vrml_check --rung-budget`). -/
register_option vermilion.rungBudget : Nat := {
  defValue := 50000
  descr := "vrml ladder: heartbeat budget per rung (×1000 raw heartbeats)"
}

open Lean in
/-- Budget for the `scalar_saturate` rung, which legitimately spends more
than the generic rungs (kernel-checked `have` saturation before omega). -/
register_option vermilion.saturateBudget : Nat := {
  defValue := 1000000
  descr := "vrml ladder: heartbeat budget for scalar_saturate (×1000)"
}

open Lean in
/-- Budget for the final `smt` rung. `0` = uncapped — the interactive
default, safe because nothing runs after it; sweeps cap it so one
cvc5-resistant goal cannot stall a whole manifest. -/
register_option vermilion.smtBudget : Nat := {
  defValue := 0
  descr := "vrml ladder: heartbeat budget for the smt rung (×1000; 0 = uncapped)"
}

open Lean in
/-- Wall-clock timeout (seconds) handed to cvc5 by the `smt` rung.
Heartbeat budgets cannot interrupt the solver — it is native code where
heartbeats never tick (measured: DL8 sweep, two number-theory units
sitting in cvc5's JustificationStrategy for half an hour) — so bounding
the rung at all REQUIRES the solver's own timeout. `0` = none, the
interactive default. -/
register_option vermilion.smtTimeout : Nat := {
  defValue := 0
  descr := "vrml ladder: cvc5 wall-clock timeout in seconds (0 = none)"
}

open Lean in
/-- Path of a JSON object `{statement_hash: rung}` recording which ladder
rung last closed each obligation (`vrml_check` writes it from the
`trace.vrml.ladder` output and passes this option). The ladder tries the
recorded rung first and falls back to the full order. Every proof is still
produced and kernel-checked on every run, so a stale or wrong hint costs
one failed rung, never a verdict (issue #9). Empty = no hints. -/
register_option vermilion.rungHints : String := {
  defValue := ""
  descr := "vrml ladder: JSON file of statement-hash → winning-rung hints"
}

open Lean in
/-- The hint table, loaded once per process and path. -/
initialize rungHintCache : IO.Ref (Option (String × Std.HashMap String String)) ←
  IO.mkRef none

open Lean in
/-- Load the rung-hint table at `path` (empty on any read or parse error:
hints are an optimization, never required). -/
def loadRungHints (path : String) : IO (Std.HashMap String String) := do
  if let some (cached, table) ← rungHintCache.get then
    if cached == path then return table
  let table : Std.HashMap String String ← try
      let text ← IO.FS.readFile path
      match Json.parse text with
      | .ok (.obj entries) =>
        pure <| entries.foldl (fun acc key value =>
          match value with
          | .str rung => acc.insert key rung
          | _ => acc) {}
      | _ => pure {}
    catch _ => pure {}
  rungHintCache.set (some (path, table))
  return table

open Lean Meta in
/-- The statement hash of the generated obligation currently being
elaborated: read from its companion `<leaf>_meta` definition (the last
field of the `ObligationMeta` literal). `none` outside a generated
obligation. -/
def currentStatementHash? (declName? : Option Name) : MetaM (Option String) := do
  let some declName := declName? | return none
  let some info := (← getEnv).find? (declName.appendAfter "_meta") | return none
  let some value := info.value? | return none
  match value.getAppArgs.back? with
  | some (.lit (.strVal hash)) => return some hash
  | _ => return none

def requiresVC (precondition : Prop) : Prop := precondition

def ensuresVC (context postcondition : Prop) : Prop := context → postcondition

def assertVC (context assertion : Prop) : Prop := context → assertion

def callRequiresVC (context calleeRequires : Prop) : Prop :=
  context → calleeRequires

open Lean Meta Elab Tactic in
/-- When the goal or a hypothesis mentions the symbolic word modulus
`Vermilion.usizeMod` (an unpinned crate's `usize`/`isize`, issue #26), split
on its two possible values and substitute each: the goal must then hold at
a 32-bit AND at a 64-bit word, exactly Verus's `Either32Or64` reading, and
every clip becomes a remainder by a literal that the arithmetic rungs read.
Does nothing otherwise, so pinned and usize-free obligations are
unchanged. -/
elab "vrml_usize_facts" : tactic => do
  let goal ← getMainGoal
  let mentions (e : Expr) : MetaM Bool := do
    return (← instantiateMVars e).containsConst (· == ``Vermilion.usizeMod)
  let mut found ← mentions (← goal.getType)
  unless found do
    for decl in (← goal.getDecl).lctx do
      unless decl.isImplementationDetail do
        if ← mentions decl.type then
          found := true
          break
  if found then
    evalTactic (← `(tactic|
      (rcases Vermilion.usizeMod_cases' with _vrml_usize | _vrml_usize <;>
        simp only [_vrml_usize, Vermilion.emod_usize32, Vermilion.emod_usize64] at *)))

/-- Evaluate the prelude bit operations on literal operands (and nothing
else): the `subst_bits` rung's closing step. -/
macro "vrml_eval_bits" : tactic =>
  `(tactic| (simp [Vermilion.Bits.band, Vermilion.Bits.bor, Vermilion.Bits.bxor,
    Vermilion.Bits.shl, Vermilion.Bits.shr, Vermilion.Bits.sband, Vermilion.Bits.sbor,
    Vermilion.Bits.sbxor, Vermilion.Bits.sshl, Vermilion.Bits.sshr]; done))

/-- Collapse `dite` range guards (e.g. recursive `spec fn` `_h_range`) BEFORE
`vrml_norm` unfolds `inUnsignedRange`/`inSignedRange` inside `dite` conditions
(which would desynchronize the condition from its `Decidable` instance at
`implicit` transparency). Implemented right after `reduceIteAccessors`. -/
syntax "vrml_reduce_dite_pre" : tactic

/-- Normalization shared by every discharger rung. -/
macro "vrml_norm" : tactic =>
  `(tactic|
    ((try vrml_reduce_dite_pre);
     (try simp only [Vermilion.inUnsignedRange, Vermilion.inSignedRange,
      Vermilion.natClip, Vermilion.sclip, Vermilion.iteP,
      Int.reducePow, Nat.reducePow] at *); try vrml_usize_facts))

/-- `vrml_norm` extended with extra simp arguments (the revealed spec-fn
definitions and broadcast hints of `vrml [ids]`). Implemented below via
demand-driven selective unfolding so obligations only unfold spec-fn
definitions that actually appear in the current goal / hypotheses. -/
syntax "vrml_norm" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

/-- Linear side-condition solver used by the collection simp rung. Unfold
cardinality models only after plain `omega` fails, keeping main expressions
abstract while exposing the nonnegativity needed by exact `nat` clips. -/
macro "vrml_side_omega" : tactic =>
  `(tactic| first
    | omega
    | (simp_all [Vermilion.Seq.len, Vermilion.Set.len,
        Vermilion.Multiset.len, Vermilion.Multiset.count]; omega))


open Lean Meta Elab Tactic in
/-- Scalar saturation (the Lean-native counterpart of Aeneas's
`scalar_tac`, issue #35): make bounded-array arithmetic linear.

1. collapse sequence updates (`index_update_*`) so ensures goals read
   through the write chain;
2. instantiate every hypothesis `∀ i, (lo ≤ i ∧ i < hi) → P i` at the
   integers `lo..hi-1`, where `hi` is a literal or a `Seq.len` pinned
   to a literal by an equation in context (contract foralls, view
   range facts) — capped, so a huge bound cannot blow up the rung;
3. for every pair of instantiated atom bounds `0 ≤ x, x < c` and
   `0 ≤ y, y < d`, add `0 ≤ x*y` and `x*y < c*d` (each a two-line
   `nlinarith`), making products of bounded limbs plain atoms;
4. finish with `omega`, which handles the remaining linear goal
   including `%`/`/` by literals (machine-width wraps).

Every added fact is kernel-checked on the spot; the rung adds no
axioms and fails like any other rung if `omega` cannot finish. -/
elab "vrml_scalar_saturate" : tactic => do
  evalTactic (← `(tactic| vrml_norm))
  evalTactic (← `(tactic|
    try simp (disch := omega) only [Vermilion.Seq.index_update_same,
      Vermilion.Seq.index_update_other, Vermilion.Seq.len_update,
      Vermilion.Seq.len_fill]))
  -- literal value of an Int numeral expression
  let intLit? (e : Expr) : Option Int := e.int?
  -- pass 1: Seq.len equations pinning lengths to literals
  let g ← getMainGoal
  let lenMap ← g.withContext do
    let mut m : Array (Expr × Int) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``Eq, #[_, lhs, rhs]) =>
        let lhs := lhs.cleanupAnnotations
        if lhs.isAppOf ``Vermilion.Seq.len then
          if let some n := intLit? rhs.cleanupAnnotations then m := m.push (lhs, n)
      | _ => pure ()
    pure m
  -- pass 2: instantiate bounded foralls (cap total work). Small ranges
  -- are instantiated exhaustively; every range is additionally
  -- instantiated at the literal `Seq.index` indices that occur in the
  -- goal or a hypothesis (the issue-#35 indexed-operand bridge: a
  -- 32-byte array's contract forall exceeds the exhaustive cap, but the
  -- goal names exactly the index it reads).
  let mut budget : Nat := 64
  let (hyps, occIdx) ← (← getMainGoal).withContext do
    let g ← getMainGoal
    let mut out : Array (Name × Int × Int) := #[]
    let mut roots : Array Expr := #[(← g.getType)]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      roots := roots.push ty
      if decl.userName.hasMacroScopes then continue
      match ty with
      | .forallE _ bty body _ =>
        unless bty.cleanupAnnotations.isConstOf ``Int do continue
        match body.cleanupAnnotations with
        | .forallE _ guard _ _ =>
          match guard.cleanupAnnotations.getAppFnArgs with
          | (``And, #[lhsG, rhsG]) =>
            let lo? := match lhsG.cleanupAnnotations.getAppFnArgs with
              | (``LE.le, #[_, _, l, _]) => intLit? l.cleanupAnnotations
              | _ => none
            let hi? := match rhsG.cleanupAnnotations.getAppFnArgs with
              | (``LT.lt, #[_, _, _, h]) =>
                let h := h.cleanupAnnotations
                match intLit? h with
                | some n => some n
                | none => lenMap.findSome? fun (t, n) =>
                    if t == h then some n else none
              | _ => none
            match lo?, hi? with
            | some lo, some hi =>
              if hi > lo then
                out := out.push (decl.userName, lo, hi)
            | _, _ => pure ()
          | _ => pure ()
        | _ => pure ()
      | _ => pure ()
    -- occurring literal `Seq.index` indices (explicit-stack subterm scan)
    let mut stack : Array Expr := roots
    let mut occ : Array Int := #[]
    while stack.size > 0 do
      let e := stack.back!.cleanupAnnotations
      stack := stack.pop
      match e.getAppFnArgs with
      | (``Vermilion.Seq.index, #[_, _, _, i]) =>
        if let some n := intLit? i.cleanupAnnotations then
          unless occ.contains n do occ := occ.push n
      | _ => pure ()
      match e with
      | .app f a => stack := (stack.push f).push a
      | .forallE _ t b _ => stack := (stack.push t).push b
      | .lam _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b => stack := stack.push b
      | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    pure (out, occ)
  trace[vrml.ladder] "scalar_saturate: {hyps.size} bounded foralls, {lenMap.size} len pins, {occIdx.size} occurring indices"
  for (hn, lo, hi) in hyps do
    let mut targets : Array Int := #[]
    if (hi - lo).toNat ≤ 16 then
      let mut k := lo
      while k < hi do
        targets := targets.push k
        k := k + 1
    for n in occIdx do
      if lo ≤ n && n < hi && !targets.contains n then
        targets := targets.push n
    for k in targets do
      if budget == 0 then break
      let kLit := Syntax.mkNumLit (toString k)
      let hId := mkIdent hn
      evalTactic (← `(tactic|
        try have := $hId ($kLit : Int) (by omega)))
      budget := budget - 1
  -- the instantiated facts arrive as `inUnsignedRange`/conjunctions:
  -- normalize and split so pass 3 sees atom bounds
  evalTactic (← `(tactic| vrml_norm))
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  -- bit↔arithmetic bridge (issue #35 / DL4): with operand ranges now in
  -- context, collapse in-range unsigned clips first so range bounds are
  -- visible to omega, then rewrite disjoint bit-range ORs BEFORE general
  -- left-shift-to-mul (bottom-up simp would otherwise turn `shl` into `*`
  -- before `bor_shl_eq_add` can match `bor _ _ (shl _ _ _)`).
  evalTactic (← `(tactic|
    try simp (disch := omega) only [Vermilion.emod_eq_self_of_ediv_eq_zero,
      Vermilion.emod_emod_of_le] at *))
  evalTactic (← `(tactic|
    try simp (disch := first | omega | (simp only [Int.reduceToNat, Int.reducePow, Nat.reducePow]; omega)) only [
      Vermilion.Bits.bor_shl_eq_add,
      Int.reduceToNat, Int.reducePow] at *))
  evalTactic (← `(tactic|
    try simp (disch := first | omega | (simp only [Int.reduceToNat, Int.reducePow, Nat.reducePow]; omega)) only [
      Vermilion.Bits.shr_eq_div,
      Vermilion.Bits.shl_eq_mul,
      Vermilion.Bits.bxor_allOnes_eq_sub, Vermilion.Bits.bxor_mask_eq_sub,
      Int.reduceToNat, Int.reducePow] at *))
  evalTactic (← `(tactic|
    try simp (disch := omega) only [Vermilion.emod_eq_self_of_ediv_eq_zero] at *))
  if (← getUnsolvedGoals).isEmpty then return
  -- pass 3: bound exactly the products that occur in the goal or a
  -- hypothesis, using the NAMED atom-bound hypotheses (one cheap
  -- nlinarith over four explicit facts per product)
  let (prods, lows, ups) ← (← getMainGoal).withContext do
    let g ← getMainGoal
    let mut roots : Array Expr := #[(← g.getType)]
    let mut lows : Array (Expr × Name) := #[]
    let mut ups : Array (Expr × Int × Name) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      roots := roots.push ty
      match ty.getAppFnArgs with
      | (``LE.le, #[_, _, l, x]) =>
        if intLit? l.cleanupAnnotations == some 0 then
          lows := lows.push (x.cleanupAnnotations, decl.userName)
      | (``LT.lt, #[_, _, x, c]) =>
        if let some n := intLit? c.cleanupAnnotations then
          if n > 1 then ups := ups.push (x.cleanupAnnotations, n, decl.userName)
      | _ => pure ()
    -- explicit-stack subterm scan for Int products
    let mut stack : Array Expr := roots
    let mut prods : Array (Expr × Expr) := #[]
    while stack.size > 0 do
      let e := stack.back!.cleanupAnnotations
      stack := stack.pop
      match e.getAppFnArgs with
      | (``HMul.hMul, #[_, _, _, _, x, y]) =>
        let x := x.cleanupAnnotations
        let y := y.cleanupAnnotations
        unless prods.any (fun (a, b) => a == x && b == y) do
          prods := prods.push (x, y)
      | _ => pure ()
      match e with
      | .app f a => stack := (stack.push f).push a
      | .forallE _ t b _ => stack := (stack.push t).push b
      | .lam _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b => stack := stack.push b
      | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    pure (prods, lows, ups)
  let mut pairBudget : Nat := 32
  for (x, y) in prods do
    if pairBudget == 0 then break
    let lowOf? (t : Expr) : Option Name :=
      lows.findSome? fun (a, n) => if a == t then some n else none
    let upOf? (t : Expr) : Option (Int × Name) :=
      ups.findSome? fun (a, c, n) => if a == t then some (c, n) else none
    match lowOf? x, lowOf? y, upOf? x, upOf? y with
    | some lx, some ly, some (cx, ux), some (cy, uy) =>
      let cap := Syntax.mkNumLit (toString (cx * cy))
      let xs ← (← getMainGoal).withContext do Lean.PrettyPrinter.delab x
      let ys ← (← getMainGoal).withContext do Lean.PrettyPrinter.delab y
      -- The upper bound is the closed-form product inequality
      -- (`mul_lt_mul''`), NOT `nlinarith`: nlinarith defaults to
      -- multiplying the WHOLE hypothesis context, which pass-2 forall
      -- instantiation has grown to ~100 hyps, and its O(n²) native
      -- recursion then SIGABRTs the build (dalek-lite DL8 `mul`, #51).
      -- The direct lemma needs only the four bound facts.
      evalTactic (← `(tactic|
        try have : 0 ≤ ($xs) * ($ys) ∧ ($xs) * ($ys) < $cap :=
          ⟨mul_nonneg $(mkIdent lx) $(mkIdent ly),
           mul_lt_mul'' $(mkIdent ux) $(mkIdent uy) $(mkIdent lx) $(mkIdent ly)⟩))
      pairBudget := pairBudget - 1
    | _, _, _, _ => pure ()
  evalTactic (← `(tactic| omega))

open Lean Meta Elab Tactic in
/-- Guard splitting (dalek-lite DL5): Dafny-method-style call contracts
arrive as implication pairs `G → …` / `¬G → …` over *opaque*
propositional guards — e.g. subtle's `choice_is_true c` in constant-time
`conditional_swap`/`conditional_assign` contracts. SMT backends
case-split such atoms for free at the SAT level; none of our generic
rungs will. This rung `by_cases`-splits on each distinct opaque guard
atom found as a top-level implication antecedent (arithmetic atoms and
logical structure are excluded — the arithmetic rungs own those), capped
at 3 atoms (≤ 8 branches), then closes every branch with `simp_all` and
`omega`. Purely classical reasoning, no axioms beyond `Classical.em`. -/
elab "vrml_guard_split" : tactic => do
  evalTactic (← `(tactic| vrml_norm))
  let atoms ← (← getMainGoal).withContext do
    let mut out : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      unless ty.isArrow do continue
      match ty with
      | .forallE _ ant _ _ =>
        let atom := match ant.cleanupAnnotations.getAppFnArgs with
          | (``Not, #[p]) => p.cleanupAnnotations
          | _ => ant.cleanupAnnotations
        match atom.getAppFnArgs with
        | (``LE.le, _) | (``LT.lt, _) | (``GE.ge, _) | (``GT.gt, _)
        | (``Eq, _) | (``Ne, _) | (``And, _) | (``Or, _)
        | (``Not, _) | (``Iff, _) => pure ()
        | _ =>
          unless (← inferType atom).isProp do continue
          unless out.any (· == atom) do out := out.push atom
      | _ => pure ()
    pure out
  if atoms.isEmpty then
    throwError "guard_split: no opaque guard atoms to split on"
  let mut count : Nat := 0
  for atom in atoms do
    if count ≥ 3 then break
    let stx ← (← getMainGoal).withContext do
      Lean.PrettyPrinter.delab atom
    let hName := mkIdent (Name.mkSimple s!"vrml_guard_{count}")
    evalTactic (← `(tactic| all_goals try by_cases $hName : $stx))
    count := count + 1
  evalTactic (← `(tactic| all_goals simp_all))
  evalTactic (← `(tactic| all_goals try omega))

open Lean Meta Elab Tactic in
/-- Collect constant names of generated datatype predicates (`*.is_*`) and
accessors (`*.get_*`) occurring in the current goal and local context, using
an explicit heap stack (no native recursion). When `onlyPrefixes?` is `some ps`,
keep only declarations whose parent namespace is in `ps` or starts with
`vermilion.tuple_` — avoiding rewriting unsplit struct projections across large
contexts. -/
private def collectDatatypeAccessorNames (goal : MVarId)
    (onlyPrefixes? : Option (Array Name) := none) : MetaM (Array Name) :=
  goal.withContext do
    let mut stack : Array Expr := #[(← goal.getType)]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        stack := stack.push (← instantiateMVars decl.type)
    let mut out : Array Name := #[]
    let mut visited : Nat := 0
    while stack.size > 0 && visited < 40000 do
      visited := visited + 1
      let e := stack.back!
      stack := stack.pop
      match e with
      | .const n _ =>
        if let .str p s := n then
          if s.startsWith "is_" || s.startsWith "get_" then
            let keep := match onlyPrefixes? with
              | none => true
              | some ps => ps.contains p || p.toString.startsWith "vermilion.tuple_"
            if keep then
              unless out.contains n do out := out.push n
      | .app f a => stack := (stack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    return out

open Lean Meta Elab Tactic in
/-- Collect inductive type names that appear as constructor applications in the
current goal or local context (so `simp only` only loads `is_*`/`get_*` lemmas
for datatypes whose constructors actually appear and can reduce). -/
private def collectConstructedTypeNames (goal : MVarId) : MetaM (Array Name) :=
  goal.withContext do
    let env ← getEnv
    let mut stack : Array Expr := #[(← goal.getType)]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        stack := stack.push (← instantiateMVars decl.type)
    let mut out : Array Name := #[]
    let mut visited : Nat := 0
    while stack.size > 0 && visited < 40000 do
      visited := visited + 1
      let e := stack.back!
      stack := stack.pop
      match e with
      | .const n _ =>
        if let some (.ctorInfo ci) := env.find? n then
          unless out.contains ci.induct do out := out.push ci.induct
      | .app f a => stack := (stack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    return out

open Lean Meta Elab Tactic in
/-- Convert syntactic arrow-to-`False` hypotheses (`P → False`) to `Not P`
(`¬ P`) in O(n) via definitional `changeLocalDecl`, without using `simp only
[imp_false]` (which loops in Lean 4 because `Not P` is definitionally
`P → False`). Also unfolds double negations `¬ ¬ P` to `P` via `not_not`. -/
private def normalizeImpFalse : TacticM Bool := do
  let g ← getMainGoal
  let toChange ← g.withContext do
    let mut out : Array (FVarId × Expr) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty with
      | .forallE _ dom body _ =>
        if !body.hasLooseBVar 0 && body.cleanupAnnotations.isConstOf ``False then
          let dom := dom.cleanupAnnotations
          if ← Meta.isProp dom then
            out := out.push (decl.fvarId, mkApp (mkConst ``Not) dom)
      | _ => pure ()
    return out
  if toChange.isEmpty then return false
  let mut curG := g
  for (fid, newTy) in toChange do
    curG ← curG.changeLocalDecl fid newTy (checkDefEq := false)
  replaceMainGoal [curG]
  evalTactic (← `(tactic| try simp only [not_not] at *))
  return true

open Lean Meta Elab Tactic in
/-- Add equational lemmas (or unfold-decl fallback) for generated `is_*`/`get_*`
datatype predicates/accessors to a `SimpTheorems` set. -/
private def addAccessorLemmas (st : SimpTheorems) (names : Array Name) :
    MetaM SimpTheorems := do
  let mut st := st
  for n in names do
    match ← getEqnsFor? n with
    | some eqns =>
      for eq in eqns do
        st ← st.addConst eq
    | none =>
      st ← st.addDeclToUnfold n
  return st

open Lean Meta Elab Tactic in
/-- Simplify all hypotheses OTHER than `keepFVars` (plus the target) using
`keepFVars` and `extraConsts`, so `by_cases` / branch-split hypotheses are
never rewritten to `True` by themselves (`simp only [h] at *` footgun). -/
private def simpOtherHypsWith (keepFVars : Array FVarId) (extraConsts : Array Name) :
    TacticM Unit := do
  let g ← getMainGoal
  let mut st : SimpTheorems := {}
  for fid in keepFVars do
    st ← g.withContext do st.add (.fvar fid) #[] (mkFVar fid)
  for c in extraConsts do
    st ← g.withContext do st.addConst c
  let toSimp ← g.withContext do
    let mut ids : Array FVarId := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if keepFVars.contains decl.fvarId then continue
      ids := ids.push decl.fvarId
    return ids
  let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
  match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
  | none => replaceMainGoal []
  | some (_, g') => replaceMainGoal [g']

private theorem pred_ite_false_true {α : Sort u} (f : α → Prop) (p : Prop) [Decidable p]
    {a b : α} (ha : f a = False) (hb : f b = True) :
    f (if p then a else b) = ¬ p := by
  by_cases h : p <;> simp [h, ha, hb]

private theorem pred_ite_true_false {α : Sort u} (f : α → Prop) (p : Prop) [Decidable p]
    {a b : α} (ha : f a = True) (hb : f b = False) :
    f (if p then a else b) = p := by
  by_cases h : p <;> simp [h, ha, hb]

private theorem ediv_nonneg_of_nonneg_pos {a k : Int} (ha : 0 ≤ a) (hk : 0 < k) :
    0 ≤ a / k :=
  Int.ediv_nonneg ha (Int.le_of_lt hk)

private theorem ediv_lt_of_lt_pos {a b k : Int} (ha : 0 ≤ a) (hab : a < b) (hk : 0 < k) :
    a / k < b := by
  have h1 : k * (a / k) ≤ a := by
    have hdiv := Int.emod_def a k
    have hmod := Int.emod_nonneg a (Int.ne_of_gt hk)
    omega
  have hnn : 0 ≤ a / k := Int.ediv_nonneg ha (Int.le_of_lt hk)
  have h2 : a / k ≤ k * (a / k) := by nlinarith
  omega

private theorem vrml_emod_eq_of_lt {a m : Int} (h0 : 0 ≤ a) (h1 : a < m) :
    Vermilion.emod a m = a := by
  have hm : m ≠ 0 := by omega
  rw [Vermilion.emod_of_ne_zero a hm]
  exact Int.emod_eq_of_lt h0 h1

private theorem add_one_add_one (a : Int) : (a + 1) + 1 = a + 2 := by omega

private theorem vrml_emod_mod_of_le (a b c : Int) (hb : 0 < b) (hbc : b ≤ c) :
    Vermilion.emod a b % c = Vermilion.emod a b := by
  rw [Vermilion.emod_of_ne_zero a (by omega)]
  exact Vermilion.emod_emod_of_le a b c hb hbc

open Lean Meta Elab Tactic in
/-- Pure `MetaM` linear-arithmetic closer:
1. O(1) fast paths (`a = a`, `a ≤ a`, ground `Int` comparisons, exact `LCtx` hit);
2. O(1) unprovable-binder rejection (e.g. `0 ≤ k` / `k < hi` inside `fun k => ...`
   where `k` occurs on only one side of the relation and in zero `LCtx` hypotheses);
3. Passes ONLY relevant linear hypotheses directly to `Lean.Elab.Tactic.Omega.omega`
   (zero `MVarId.clear` loop, zero syntax elaboration overhead), generalizing
   `chooseSpec` atoms only when `tgt` mentions `chooseSpec`. -/
private def fastOmegaCloseGoal (g : MVarId) : MetaM Bool := do
  let quickHit? : Option Expr ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    match tgt.getAppFnArgs with
    | (``Eq, #[_, lhs, rhs]) =>
      if lhs.cleanupAnnotations == rhs.cleanupAnnotations then
        return some (← mkEqRefl lhs)
    | (``LE.le, #[t, _, a, b]) =>
      if t.cleanupAnnotations.isConstOf ``Int then
        let a := a.cleanupAnnotations
        let b := b.cleanupAnnotations
        if a == b then
          return some (← mkAppM ``Int.le_refl #[a])
        if let (some av, some bv) := (← getIntValue? a, ← getIntValue? b) then
          if av ≤ bv then return some (← mkDecideProof tgt)
          else return none
    | (``LT.lt, #[t, _, a, b]) =>
      if t.cleanupAnnotations.isConstOf ``Int then
        if let (some av, some bv) := (← getIntValue? a.cleanupAnnotations, ← getIntValue? b.cleanupAnnotations) then
          if av < bv then return some (← mkDecideProof tgt)
          else return none
    | _ => pure ()
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).cleanupAnnotations == tgt then
        return some (mkFVar decl.fvarId)
    return none
  if let some prf := quickHit? then
    g.assign prf
    return true
  let saved ← saveState
  let ok ← tryCatchRuntimeEx (do
    let (earlyReject, keepFVars, csKeepFVars, csAtoms) ← g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let tgtFalse := tgt.isConstOf ``False
      let hasBits (e : Expr) : Bool :=
        e.containsConst fun n => n.toString.startsWith "Vermilion.Bits."
      -- Detect `Seq.index` OUTSIDE `Vermilion.chooseSpec` predicates: a bound
      -- like `0 ≤ chooseSpec (...)` or `chooseSpec (...) < read_idx` is a pure
      -- index bound even though the `chooseSpec` predicate mentions `Seq.index`.
      let hasOuterSeqIdx (root : Expr) : Bool := Id.run do
        let mut stack : Array Expr := #[root]
        let mut steps : Nat := 0
        while stack.size > 0 && steps < 4000 do
          steps := steps + 1
          let e := stack.back!.cleanupAnnotations
          stack := stack.pop
          if e.isAppOf ``Vermilion.chooseSpec then continue
          if e.isAppOf ``Vermilion.Seq.index then return true
          match e with
          | .app f a => stack := (stack.push f).push a
          | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
          | .letE _ t v b _ => stack := ((stack.push t).push v).push b
          | .mdata _ b | .proj _ _ b => stack := stack.push b
          | _ => pure ()
        return false
      let tgtBits := hasBits tgt
      let tgtIdx := hasOuterSeqIdx tgt
      let tgtCS := tgt.containsConst (· == ``Vermilion.chooseSpec)
      let tgtIntFVars : Array FVarId ← do
        let mut s : Array FVarId := #[]
        for fv in (collectFVars {} tgt).fvarIds do
          if let some d := (← getLCtx).find? fv then
            if (← instantiateMVars d.type).cleanupAnnotations.isConstOf ``Int then
              s := s.push fv
        pure s
      -- Check if an `Int` FVar appears on ONLY ONE side of a binary relation
      -- (`a ≤ b`, `a < b`, `a = b`) and in ZERO surviving `LCtx` hypotheses:
      -- such a goal (e.g. `0 ≤ k` inside `fun k => ...`) is unprovable by `omega`.
      let oneSidedIntFVars : Array FVarId := match tgt.getAppFnArgs with
        | (``LE.le, #[_, _, a, b]) | (``LT.lt, #[_, _, a, b]) | (``Eq, #[_, a, b]) =>
          tgtIntFVars.filter fun fv =>
            (a.containsFVar fv && !b.containsFVar fv) || (!a.containsFVar fv && b.containsFVar fv)
        | _ => #[]
      let mut keep : Array FVarId := #[]
      let mut csKeep : Array FVarId := #[]
      let mut seenOneSided : Array Bool := oneSidedIntFVars.map fun _ => false
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if !(← isProp ty) then continue
        if ty.isForall && !(ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False) then
          continue
        if ty.isAppOf ``Iff || ty.isAppOf ``Exists then
          continue
        let tyHasCS := ty.containsConst (· == ``Vermilion.chooseSpec)
        if !tgtFalse && !tgtCS && tyHasCS then
          continue
        if !tgtFalse && !tgtIdx && hasOuterSeqIdx ty then
          let sharesTgtInt := tgtIntFVars.any fun fv => ty.containsFVar fv
          if !sharesTgtInt then
            continue
        let isDisj := match ty.getAppFnArgs with
          | (``Or, _) => true
          | (``Not, #[inner]) => inner.cleanupAnnotations.isAppOf ``And
          | _ =>
            ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False &&
              ty.bindingDomain!.cleanupAnnotations.isAppOf ``And
        if isDisj then
          if !tgtBits && hasBits ty then continue
          if !tgtFalse && !tgtIdx && hasOuterSeqIdx ty then continue
        keep := keep.push decl.fvarId
        if tyHasCS then csKeep := csKeep.push decl.fvarId
        for i in List.range oneSidedIntFVars.size do
          if !seenOneSided[i]! && ty.containsFVar oneSidedIntFVars[i]! then
            seenOneSided := seenOneSided.set! i true
      if !tgtFalse && !oneSidedIntFVars.isEmpty && seenOneSided.any (· == false) then
        return (true, #[], #[], #[])
      let mut atoms : Array Expr := #[]
      if tgtCS || (tgtFalse && !csKeep.isEmpty) then
        let collectCS (root : Expr) (cur : Array Expr) : Array Expr := Id.run do
          let mut out := cur
          let mut stack : Array Expr := #[root]
          let mut steps : Nat := 0
          while stack.size > 0 && steps < 4000 && out.size < 6 do
            steps := steps + 1
            let e := stack.back!.cleanupAnnotations
            stack := stack.pop
            if e.isAppOf ``Vermilion.chooseSpec && !e.hasLooseBVars then
              unless out.any (· == e) do out := out.push e
              continue
            match e with
            | .app f a => stack := (stack.push f).push a
            | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
            | .letE _ t v b _ => stack := ((stack.push t).push v).push b
            | .mdata _ b | .proj _ _ b => stack := stack.push b
            | _ => pure ()
          return out
        atoms := collectCS tgt atoms
        for fid in csKeep do
          let ty := (← instantiateMVars (← fid.getType)).cleanupAnnotations
          atoms := collectCS ty atoms
      return (false, keep, csKeep, atoms)
    if earlyReject then return false
    let mut gCur := g
    let mut factExprs : List Expr := keepFVars.toList.map mkFVar
    if !csAtoms.isEmpty then
      try
        let mut genArgs : Array GeneralizeArg := #[]
        for (a, i) in csAtoms.zipIdx do
          genArgs := genArgs.push { expr := a, xName? := some (Name.mkSimple s!"_vrml_cs_{i}") }
        let (fvarSubst, _, gGen) ← gCur.generalizeHyp genArgs csKeepFVars {} .reducible
        gCur := gGen
        factExprs := keepFVars.toList.map fun fid => fvarSubst.get fid
      catch _ => pure ()
    let preFVars ← gCur.withContext do
      let mut s : Std.HashSet FVarId := {}
      for d in ← getLCtx do s := s.insert d.fvarId
      pure s
    let some gContra ← gCur.falseOrByContra | return true
    let allFacts ← gContra.withContext do
      let mut extras : List Expr := []
      for d in ← getLCtx do
        if !d.isImplementationDetail && !preFVars.contains d.fvarId then
          if ← isProp d.type then
            extras := mkFVar d.fvarId :: extras
      pure (extras ++ factExprs)
    gContra.withContext do
      Lean.Elab.Tactic.Omega.omega allFacts gContra
    return true)
    (fun _ => do saved.restore; return false)
  if !ok then saved.restore
  return ok

open Lean Meta Elab Tactic in
/-- Run `omega` with quantified (`∀`/`Iff`/`Exists`) and irrelevant
`Seq.index`/`chooseSpec` hypotheses excluded (fast, zero `clear` overhead,
restores full state on failure). -/
private def tryFastOmega : TacticM Bool := do
  let origGoals ← getGoals
  let g :: restGoals := origGoals | return true
  if ← fastOmegaCloseGoal g then
    setGoals restGoals
    return true
  return false

open Lean Meta Elab Tactic in
/-- Targeted, memoized `Seq`-simplifier used by `vrml_quant_saturate`:
1. Simplifies ONLY the target + hypotheses that actually contain a `Seq`
   transform op (or arithmetic cancel / extra lemma), skipping irrelevant
   element bounds and dead `Exists → ...` arrows;
2. Only includes `Seq.subrange_zero_of_eq_len` when `LCtx` contains a non-`∀`
   `Seq.len` equality/exit bound;
3. Uses `fastOmegaCloseGoal` directly as `Simp.Discharge` with an outside-binder
   cache so duplicate discharges (`0 ≤ read_idx`, `read_idx + 1 ≤ orig.len`)
   pay `omega` at most ONCE! -/
private def qsSimpSeq
    (extraLemmas : Array Name := #[])
    (lenOnly : Bool := false)
    (skipLen : Bool := false)
    (targetOnly : Bool := false)
    (fullSeq : Bool := false) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let g ← getMainGoal
  let baseLCtxSize ← g.withContext do return (← getLCtx).decls.size
  let (hypsToSimp, hasLenExit) ← g.withContext do
    let hasSeqOp (e : Expr) : Bool := e.containsConst fun n =>
      n == ``Vermilion.Seq.subrange || n == ``Vermilion.Seq.dropLast ||
      n == ``Vermilion.Seq.push || n == ``Vermilion.Seq.update ||
      n == ``Vermilion.Seq.last || n == ``ite || n == ``dite ||
      n == ``HSub.hSub || n == ``HAdd.hAdd ||
      extraLemmas.contains n
    let mut hyps : Array FVarId := #[]
    let mut lenExit := false
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if !(← isProp ty) then continue
      let isNonForall := !ty.isForall || (ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False)
      if isNonForall && !lenExit && ty.containsConst (· == ``Vermilion.Seq.len) then
        match ty.getAppFnArgs with
        | (``Eq, _) | (``LE.le, _) | (``GE.ge, _) | (``Not, _) => lenExit := true
        | _ =>
          if ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False then
            lenExit := true
      if !targetOnly then
        -- Skip un-fired `Exists → ...` branch hypotheses (dead Iff direction),
        -- but NEVER skip `choose_spec_*` hypotheses (`(∃ k, P k) → P (chooseSpec P)`)
        -- so `choose_spec_*` stays unified with simplified `∃` hypotheses!
        let isChooseSpec := decl.userName.toString.startsWith "choose_spec"
        let isExistsArrow := !isChooseSpec && ty.isArrow &&
          ty.bindingDomain!.cleanupAnnotations.isAppOf ``Exists &&
          !ty.bindingBody!.cleanupAnnotations.isConstOf ``False
        if !isExistsArrow && hasSeqOp ty then
          hyps := hyps.push decl.fvarId
    return (hyps, lenExit)
  let ctx ← g.withContext do
    let mut st : SimpTheorems := {}
    let mut lemmas : Array Name := #[
      ``Int.zero_add, ``Int.add_zero, ``Int.sub_zero,
      ``Int.add_sub_cancel, ``Int.sub_add_cancel, ``Vermilion.add_one_add_one]
    if !skipLen then
      lemmas := lemmas ++ #[
        ``Vermilion.Seq.len_subrange, ``Vermilion.Seq.len_dropLast,
        ``Vermilion.Seq.len_push, ``Vermilion.Seq.len_update]
    if !lenOnly then
      lemmas := lemmas ++ #[
        ``Vermilion.Seq.index_subrange, ``Vermilion.Seq.index_update_same,
        ``Vermilion.Seq.index_update_other, ``Vermilion.Seq.subrange_all,
        ``if_pos, ``if_neg, ``dif_pos, ``dif_neg]
      if hasLenExit then
        lemmas := lemmas.push ``Vermilion.Seq.subrange_zero_of_eq_len
      if fullSeq then
        lemmas := lemmas ++ #[
          ``Vermilion.Seq.index_dropLast, ``Vermilion.Seq.index_dropLast_of_lt_len,
          ``Vermilion.Seq.dropLast_push, ``Vermilion.Seq.last_push,
          ``Vermilion.Seq.dropLast_update_last, ``Vermilion.Seq.last_update_last,
          ``Vermilion.Seq.dropLast_subrange, ``Vermilion.Seq.dropLast_subrange_succ,
          ``Vermilion.Seq.last_subrange, ``Vermilion.Seq.last_subrange_succ,
          ``Vermilion.Seq.subrange_zero_update_of_ge]
    for c in lemmas do
      try st ← st.addConst c catch _ => pure ()
    for c in extraLemmas do
      try st ← st.addConst c catch _ => pure ()
    Simp.mkContext { failIfUnchanged := false } #[st]
  let cacheRef ← IO.mkRef (∅ : Std.HashMap Expr (Option Expr))
  let disch : Simp.Discharge := fun prop => do
    let prop := (← instantiateMVars prop).cleanupAnnotations
    let atBase := (← getLCtx).decls.size == baseLCtxSize
    if atBase then
      if let some cached := (← cacheRef.get)[prop]? then
        return cached
    let mvar ← mkFreshExprMVar prop
    let ok ← fastOmegaCloseGoal mvar.mvarId!
    let res ← if ok then
      let prf ← instantiateMVars mvar
      if prf.hasMVar then pure none else pure (some prf)
    else
      pure none
    if atBase then
      cacheRef.modify fun m => m.insert prop res
    return res
  match (← simpGoal g ctx (discharge? := some disch) (simplifyTarget := true) (fvarIdsToSimp := hypsToSimp)).1 with
  | none => replaceMainGoal []
  | some (_, g') => replaceMainGoal [g']

open Lean Meta Elab Tactic in
elab "vrml_fast_omega" : tactic => do
  if !(← tryFastOmega) then
    throwError "vrml_fast_omega failed"

open Lean Meta Elab Tactic in
/-- Algebraically collapse datatype predicate applications over `if`-expressions
(`Option.is_Some (if c then None else Some x) = ¬ c`, `Option.is_None (...) = c`)
and then eliminate any `if c then a else b` whose guard `c` or `¬ c` is already
present as a hypothesis — WITHOUT case-splitting `split_ifs`. Reduces
`checked_add`/`checked_sub`/`checked_mul` chains in O(unique terms). -/
private def reduceIteAccessors : TacticM Bool := do
  -- Fast O(hyps) exit when no `ite`/`dite` exists anywhere in goal or context
  let hasIte ← (← getMainGoal).withContext do
    let g ← getMainGoal
    let check (e : Expr) : Bool :=
      e.containsConst fun n => n == ``ite || n == ``dite
    if check (← instantiateMVars (← g.getType)) then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if check (← instantiateMVars decl.type) then return true
    return false
  if !hasIte then return false
  let mut anyChanged := false
  for _ in List.range 3 do
    if (← getUnsolvedGoals).isEmpty then return true
    let g ← getMainGoal
    -- Step A: collapse `is_* (if p then CtorA else CtorB)` -> `p` or `¬ p`
    let predProofs ← g.withContext do
      let mut roots : Array Expr := #[(← instantiateMVars (← g.getType)).cleanupAnnotations]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          roots := roots.push (← instantiateMVars decl.type).cleanupAnnotations
      let mut seen : Array Expr := #[]
      let mut proofs : Array Expr := #[]
      let mut stack := roots
      let mut steps : Nat := 0
      while stack.size > 0 && steps < 40000 do
        steps := steps + 1
        let e := stack.back!.cleanupAnnotations
        stack := stack.pop
        if !e.hasLooseBVars && e.isApp then
          let fn := e.getAppFn
          if let .const (.str _ s) _ := fn then
            if s.startsWith "is_" then
              let arg := e.appArg!.cleanupAnnotations
              match arg.getAppFnArgs with
              | (``ite, #[α, p, inst, a, b]) =>
                unless seen.any (· == e) do
                  seen := seen.push e
                  let fExpr := e.appFn!
                  try
                    let fa := mkApp fExpr a
                    let fb := mkApp fExpr b
                    let falseE := mkConst ``False
                    let trueE := mkConst ``True
                    if (← isDefEq fa falseE) && (← isDefEq fb trueE) then
                      let ha ← mkEqRefl falseE
                      let hb ← mkEqRefl trueE
                      let prf ← mkAppOptM ``pred_ite_false_true
                        #[some α, some fExpr, some p, some inst, some a, some b, some ha, some hb]
                      proofs := proofs.push prf
                    else if (← isDefEq fa trueE) && (← isDefEq fb falseE) then
                      let ha ← mkEqRefl trueE
                      let hb ← mkEqRefl falseE
                      let prf ← mkAppOptM ``pred_ite_true_false
                        #[some α, some fExpr, some p, some inst, some a, some b, some ha, some hb]
                      proofs := proofs.push prf
                  catch _ => pure ()
              | _ => pure ()
        match e with
        | .app f a => stack := (stack.push f).push a
        | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
        | .letE _ t v b _ => stack := ((stack.push t).push v).push b
        | .mdata _ b | .proj _ _ b => stack := stack.push b
        | _ => pure ()
      return proofs
    let mut stepChanged := false
    if !predProofs.isEmpty then
      stepChanged := true
      anyChanged := true
      let g ← getMainGoal
      let mut st : SimpTheorems := {}
      for (p, idx) in predProofs.zipIdx do
        st ← g.withContext do st.add (.other (Name.mkSimple s!"_vrml_ite_pred_{idx}")) #[] p
      for c in #[``and_true, ``true_and, ``and_false, ``false_and,
                 ``not_true_eq_false, ``not_false_eq_true, ``imp_false, ``not_not,
                 ``false_implies, ``true_implies] do
        st ← g.withContext do st.addConst c
      let toSimp ← g.withContext do
        let mut ids : Array FVarId := #[]
        for decl in ← getLCtx do
          unless decl.isImplementationDetail do ids := ids.push decl.fvarId
        return ids
      let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
      match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
      | none => replaceMainGoal []; return true
      | some (_, g') => replaceMainGoal [g']
      let _ ← normalizeImpFalse
      if (← getUnsolvedGoals).isEmpty then return true
    -- Step B: collapse `if p then a else b` (and `if h : p then a else b`)
    -- when `p` or `¬ p` is in context OR provable by `tryFastOmega` (memoized
    -- per unique arithmetic guard, capped at 6 unique guards).
    let g ← getMainGoal
    let (posHyps, negHyps, iteCands) ← g.withContext do
      let mut posHyps : Array (Expr × Expr) := #[]
      let mut negHyps : Array (Expr × Expr) := #[]
      let mut work : Array (Expr × Expr) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        work := work.push ((← instantiateMVars decl.type).cleanupAnnotations, mkFVar decl.fvarId)
      let mut hSteps : Nat := 0
      while work.size > 0 && hSteps < 2000 do
        hSteps := hSteps + 1
        let (ty, prf) := work.back!
        work := work.pop
        match ty.getAppFnArgs with
        | (``And, #[a, b]) =>
          work := work.push (a.cleanupAnnotations, mkApp3 (mkConst ``And.left) a b prf)
          work := work.push (b.cleanupAnnotations, mkApp3 (mkConst ``And.right) a b prf)
        | (``Not, #[inner]) =>
          let inner := inner.cleanupAnnotations
          unless negHyps.any (·.1 == inner) do negHyps := negHyps.push (inner, prf)
        | _ =>
          if ty.isArrow then
            if ty.bindingBody!.cleanupAnnotations.isConstOf ``False then
              let inner := ty.bindingDomain!.cleanupAnnotations
              unless negHyps.any (·.1 == inner) do negHyps := negHyps.push (inner, prf)
          else
            unless posHyps.any (·.1 == ty) do posHyps := posHyps.push (ty, prf)
      let mut roots : Array Expr := #[(← instantiateMVars (← g.getType)).cleanupAnnotations]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          roots := roots.push (← instantiateMVars decl.type).cleanupAnnotations
      let mut seen : Array Expr := #[]
      -- `(isDite, α, p, inst, a, b)`
      let mut cands : Array (Bool × Expr × Expr × Expr × Expr × Expr) := #[]
      let mut stack := roots
      let mut steps : Nat := 0
      while stack.size > 0 && steps < 40000 do
        steps := steps + 1
        let e := stack.back!.cleanupAnnotations
        stack := stack.pop
        if !e.hasLooseBVars then
          match e.getAppFnArgs with
          | (``ite, #[α, p, inst, a, b]) =>
            unless seen.any (· == e) do
              seen := seen.push e
              cands := cands.push (false, α, p.cleanupAnnotations, inst, a, b)
          | (``dite, #[α, p, inst, a, b]) =>
            unless seen.any (· == e) do
              seen := seen.push e
              cands := cands.push (true, α, p.cleanupAnnotations, inst, a, b)
          | _ => pure ()
        match e with
        | .app f a => stack := (stack.push f).push a
        | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
        | .letE _ t v b _ => stack := ((stack.push t).push v).push b
        | .mdata _ b | .proj _ _ b => stack := stack.push b
        | _ => pure ()
      return (posHyps, negHyps, cands)
    let mut iteProofs : Array Expr := #[]
    let mut omegaCache : Array (Expr × Option (Bool × Expr)) := #[]
    let mut omegaBudget : Nat := 6
    let proveGuard (prop : Expr) : TacticM (Option Expr) := do
      let saved ← Tactic.saveState
      tryCatchRuntimeEx (do
        let origGoals ← getGoals
        let curG ← getMainGoal
        let m ← curG.withContext do mkFreshExprMVar prop
        setGoals [m.mvarId!]
        let isRangePred := match prop.getAppFnArgs with
          | (``Vermilion.inUnsignedRange, _) | (``Vermilion.inSignedRange, _) => true
          | _ => false
        if isRangePred then
          evalTactic (← `(tactic| try simp only [Vermilion.inUnsignedRange, Vermilion.inSignedRange]))
        let ok ← tryFastOmega
        if ok && (← getUnsolvedGoals).isEmpty then
          let prf ← instantiateMVars m
          setGoals origGoals
          return some prf
        else
          saved.restore
          return none)
        (fun _ => do saved.restore; return none)
    let rec proveSeqForall : Nat → Expr → Expr → Expr → Expr → Expr → TacticM (Option Expr)
      | 0, _, _, _, _, _ => return none
      | depth + 1, s, α, instInhab, predLam, goalProp => do
      if let some (_, hPos) := posHyps.find? (·.1 == goalProp) then
        return some hPos
      let curG ← getMainGoal
      let defEqHit? ← curG.withContext do
        for (hTy, hPrf) in posHyps do
          if hTy.isForall && (← try isDefEq hTy goalProp catch _ => pure false) then
            return some hPrf
        return none
      if defEqHit?.isSome then return defEqHit?
      let proveElemPred (x : Expr) : TacticM (Option Expr) := do
        let px ← curG.withContext do pure (predLam.beta #[x]).cleanupAnnotations
        if let some (_, h) := posHyps.find? (·.1 == px) then
          return some h
        proveGuard px
      let mkGoalFor (s' : Expr) : TacticM Expr := curG.withContext do
        withLocalDeclD `vrml_i0 (mkConst ``Int) fun i => do
          let sLen ← mkAppM ``Vermilion.Seq.len #[s']
          let zero : Expr := mkRawNatLit 0
          let zeroInt ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some zero, none]
          let h0 ← mkAppM ``LE.le #[zeroInt, i]
          let hlt ← mkAppM ``LT.lt #[i, sLen]
          let guard := mkApp2 (mkConst ``And) h0 hlt
          let idxE ← mkAppOptM ``Vermilion.Seq.index #[some α, some instInhab, some s', some i]
          let body := (predLam.beta #[idxE]).cleanupAnnotations
          mkForallFVars #[i] (← mkArrow guard body)
      match s.cleanupAnnotations.getAppFnArgs with
      | (``Vermilion.Seq.empty, _) =>
        curG.withContext do
          try return some (← mkAppOptM ``Vermilion.Seq.forall_index_empty #[some α, some instInhab, some predLam])
          catch _ => return none
      | (``Vermilion.Seq.subrange, #[_, s0, a, b]) =>
        let g0 ← mkGoalFor s0
        if let some h0 ← proveSeqForall depth s0 α instInhab predLam g0 then
          curG.withContext do
            try return some (← mkAppOptM ``Vermilion.Seq.forall_index_subrange #[some α, some instInhab, some s0, some predLam, some h0, some a, some b])
            catch _ => return none
        else return none
      | (``Vermilion.Seq.dropLast, #[_, s0]) =>
        let g0 ← mkGoalFor s0
        if let some h0 ← proveSeqForall depth s0 α instInhab predLam g0 then
          curG.withContext do
            try return some (← mkAppOptM ``Vermilion.Seq.forall_index_dropLast #[some α, some instInhab, some s0, some predLam, some h0])
            catch _ => return none
        else return none
      | (``Vermilion.Seq.dropFirst, #[_, s0]) =>
        let g0 ← mkGoalFor s0
        if let some h0 ← proveSeqForall depth s0 α instInhab predLam g0 then
          curG.withContext do
            try return some (← mkAppOptM ``Vermilion.Seq.forall_index_dropFirst #[some α, some instInhab, some s0, some predLam, some h0])
            catch _ => return none
        else return none
      | (``Vermilion.Seq.remove, #[_, s0, k]) =>
        let g0 ← mkGoalFor s0
        if let some h0 ← proveSeqForall depth s0 α instInhab predLam g0 then
          curG.withContext do
            try return some (← mkAppOptM ``Vermilion.Seq.forall_index_remove #[some α, some instInhab, some s0, some predLam, some h0, some k])
            catch _ => return none
        else return none
      | (``Vermilion.Seq.filter, #[_, s0, q]) =>
        let g0 ← mkGoalFor s0
        if let some h0 ← proveSeqForall depth s0 α instInhab predLam g0 then
          curG.withContext do
            try return some (← mkAppOptM ``Vermilion.Seq.forall_index_filter #[some α, some instInhab, some s0, some q, some predLam, some h0])
            catch _ => return none
        else return none
      | (``Vermilion.Seq.add, #[_, sa, sb]) =>
        let ga ← mkGoalFor sa
        let gb ← mkGoalFor sb
        if let some ha ← proveSeqForall depth sa α instInhab predLam ga then
          if let some hb ← proveSeqForall depth sb α instInhab predLam gb then
            curG.withContext do
              try return some (← mkAppOptM ``Vermilion.Seq.forall_index_add #[some α, some instInhab, some sa, some sb, some predLam, some ha, some hb])
              catch _ => return none
          else return none
        else return none
      | (``Vermilion.Seq.push, #[_, s0, x]) =>
        let g0 ← mkGoalFor s0
        if let some h0 ← proveSeqForall depth s0 α instInhab predLam g0 then
          if let some hx ← proveElemPred x then
            curG.withContext do
              try return some (← mkAppOptM ``Vermilion.Seq.forall_index_push #[some α, some instInhab, some s0, some x, some predLam, some h0, some hx])
              catch _ => return none
          else return none
        else return none
      | (``Vermilion.Seq.update, #[_, s0, k, x]) =>
        let g0 ← mkGoalFor s0
        if let some h0 ← proveSeqForall depth s0 α instInhab predLam g0 then
          if let some hx ← proveElemPred x then
            curG.withContext do
              try return some (← mkAppOptM ``Vermilion.Seq.forall_index_update #[some α, some instInhab, some s0, some x, some predLam, some h0, some hx, some k])
              catch _ => return none
          else return none
        else return none
      | (``Vermilion.Seq.insert, #[_, s0, k, x]) =>
        let g0 ← mkGoalFor s0
        if let some h0 ← proveSeqForall depth s0 α instInhab predLam g0 then
          if let some hx ← proveElemPred x then
            curG.withContext do
              try return some (← mkAppOptM ``Vermilion.Seq.forall_index_insert #[some α, some instInhab, some s0, some x, some predLam, some h0, some hx, some k])
              catch _ => return none
          else return none
        else return none
      | (``Vermilion.Seq.fill, #[_, _, n, x]) =>
        if let some hx ← proveElemPred x then
          curG.withContext do
            try return some (← mkAppOptM ``Vermilion.Seq.forall_index_fill #[some α, some instInhab, some x, some predLam, some hx, some n])
            catch _ => return none
        else return none
      | _ => return none
    let tryProveForallIndexProp (prop : Expr) : TacticM (Option Expr) := do
      if !prop.isForall then return none
      let curG ← getMainGoal
      let parsed? ← curG.withContext do
        let .forallE bName bDom bBody _ := prop | return none
        if !bDom.isConstOf ``Int then return none
        withLocalDeclD bName bDom fun i => do
          let body := (bBody.instantiate1 i).cleanupAnnotations
          if !body.isArrow then return none
          let guard := body.bindingDomain!.cleanupAnnotations
          let concl := body.bindingBody!.cleanupAnnotations
          let (``And, #[g0, g1]) := guard.getAppFnArgs | return none
          let (``LE.le, #[_, _, _, i0]) := g0.cleanupAnnotations.getAppFnArgs | return none
          let (``LT.lt, #[_, _, i1, lenE]) := g1.cleanupAnnotations.getAppFnArgs | return none
          if i0 != i || i1 != i then return none
          let (``Vermilion.Seq.len, #[α, s]) := lenE.cleanupAnnotations.getAppFnArgs | return none
          if s.containsFVar i.fvarId! then return none
          -- Find `Vermilion.Seq.index α instInhab s i` in `concl`
          let mut idxTerm? : Option (Expr × Expr) := none
          let mut st : Array Expr := #[concl]
          let mut steps : Nat := 0
          while st.size > 0 && steps < 400 && idxTerm?.isNone do
            steps := steps + 1
            let e := st.back!.cleanupAnnotations
            st := st.pop
            match e.getAppFnArgs with
            | (``Vermilion.Seq.index, #[_, instInhab, s', i']) =>
              if i' == i && (← try isDefEq s' s catch _ => pure false) then
                idxTerm? := some (e, instInhab)
            | _ =>
              match e with
              | .app f a => st := (st.push f).push a
              | .mdata _ b => st := st.push b
              | _ => pure ()
          let some (idxE, instInhab) := idxTerm? | return none
          let abs ← Meta.kabstract concl idxE
          if abs.containsFVar i.fvarId! then return none
          let predLam := mkLambda `x .default α abs
          return some (s, α, instInhab, predLam)
      let some (s, α, instInhab, predLam) := parsed? | return none
      proveSeqForall 8 s α instInhab predLam prop
    let proveGuardWithSplit (prop : Expr) : TacticM (Option Expr) := do
      -- Only for tiny decreases-measure guards like `0 ≤ iteP (a ≤ b) (b - a) 0`.
      let rec countNodes (e : Expr) (cap : Nat) : Nat :=
        if cap == 0 then 0
        else match e with
        | .app f a =>
          let n1 := countNodes f (cap - 1)
          if n1 + 1 >= cap then cap else n1 + 1 + countNodes a (cap - 1 - n1)
        | .mdata _ b => countNodes b cap
        | _ => 1
      if countNodes prop 60 >= 60 then return none
      let saved ← Tactic.saveState
      let hb ← IO.getNumHeartbeats
      let outerCtx ← readThe Core.Context
      let capHb : Nat :=
        if outerCtx.maxHeartbeats == 0 then 2000 * 1000
        else
          let used := hb - outerCtx.initHeartbeats
          if used >= outerCtx.maxHeartbeats then 0
          else min (2000 * 1000) (outerCtx.maxHeartbeats - used)
      if capHb == 0 then return none
      tryCatchRuntimeEx (do
        withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := hb, maxHeartbeats := capHb }) do
          let origGoals ← getGoals
          let curG ← getMainGoal
          let m ← curG.withContext do mkFreshExprMVar prop
          setGoals [m.mvarId!]
          evalTactic (← `(tactic| ((try simp only [Vermilion.iteP, Vermilion.inUnsignedRange, Vermilion.inSignedRange]); split_ifs <;> omega)))
          if (← getUnsolvedGoals).isEmpty then
            let prf ← instantiateMVars m
            setGoals origGoals
            return some prf
          else
            saved.restore
            return none)
        (fun _ => do saved.restore; return none)
    let rec proveGuardConj : Nat → Expr → TacticM (Option Expr)
      | 0, _ => return none
      | depth + 1, prop => do
      let p := prop.cleanupAnnotations
      if let some (_, hPos) := posHyps.find? (·.1 == p) then
        return some hPos
      match p.getAppFnArgs with
      | (``And, #[a, b]) =>
        if let some pa ← proveGuardConj depth a then
          if let some pb ← proveGuardConj depth b then
            return some (mkApp4 (mkConst ``And.intro) a b pa pb)
          else return none
        else return none
      | (``LE.le, #[_, _, lhs, rhs]) =>
        -- O(1) fast path: `0 ≤ Vermilion.Seq.len s` holds unconditionally.
        let seqNonneg? ← (← getMainGoal).withContext do
          match rhs.cleanupAnnotations.getAppFnArgs with
          | (``Vermilion.Seq.len, #[α, s]) =>
            let zeroInt ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none]
            if (← try isDefEq lhs zeroInt catch _ => pure false) then
              try return some (← mkAppOptM ``Vermilion.Seq.len_nonneg #[some α, some s])
              catch _ => return none
            else return none
          | _ => return none
        if seqNonneg?.isSome then return seqNonneg?
        if p.containsConst (fun n => n == ``ite || n == ``dite || n == ``Vermilion.iteP) then
          proveGuardWithSplit p
        else
          proveGuard p
      | _ =>
        if p.isForall then
          tryProveForallIndexProp p
        else
          let isArithOrRange := match p.getAppFnArgs with
            | (``LT.lt, _) | (``GT.gt, _) | (``GE.ge, _) | (``Eq, _)
            | (``Vermilion.inUnsignedRange, _) | (``Vermilion.inSignedRange, _) =>
              !(p.containsConst fun n => n == ``ite || n == ``dite || n == ``Vermilion.iteP)
            | _ => false
          if isArithOrRange then
            proveGuard p
          else
            return none
    let rec hasRangeMarker : Nat → Expr → Bool
      | 0, _ => false
      | d + 1, e =>
        let e := e.cleanupAnnotations
        match e.getAppFnArgs with
        | (``And, #[a, b]) => hasRangeMarker d a || hasRangeMarker d b
        | (``Vermilion.inUnsignedRange, _) | (``Vermilion.inSignedRange, _) => true
        | _ => e.isForall && e.containsConst (· == ``Vermilion.Seq.len)
    let mut conjBudget : Nat := 8
    for (isDite, α, pClean, inst, a, b) in iteCands do
      let decided? : Option (Bool × Expr) ← do
        if let some (_, hPos) := posHyps.find? (·.1 == pClean) then
          pure (some (true, hPos))
        else if let some (_, hNeg) := negHyps.find? (·.1 == pClean) then
          pure (some (false, hNeg))
        else if let some (_, cached) := omegaCache.find? (·.1 == pClean) then
          pure cached
        else
          let isRangeOrConjGuard := hasRangeMarker 8 pClean
          let isArithGuard := match pClean.getAppFnArgs with
            | (``LT.lt, _) | (``LE.le, _) | (``GT.gt, _) | (``GE.ge, _) | (``Eq, _) =>
              !(pClean.containsConst fun n => n == ``ite || n == ``dite)
            | _ => false
          if isRangeOrConjGuard && conjBudget > 0 then
            conjBudget := conjBudget - 1
            let res ← do
              if let some hPos ← proveGuardConj 8 pClean then
                pure (some (true, hPos))
              else
                pure none
            omegaCache := omegaCache.push (pClean, res)
            pure res
          else if isArithGuard && omegaBudget > 0 then
            omegaBudget := omegaBudget - 1
            let res ← do
              if let some hPos ← proveGuard pClean then
                pure (some (true, hPos))
              else
                let negP := mkApp (mkConst ``Not) pClean
                if let some hNeg ← proveGuard negP then
                  pure (some (false, hNeg))
                else
                  pure none
            omegaCache := omegaCache.push (pClean, res)
            pure res
          else
            pure none
      if let some (isPos, hPrf) := decided? then
        let prf? ← (← getMainGoal).withContext do
          withTransparency .default do
            try
              let lemName := match isDite, isPos with
                | false, true  => ``if_pos
                | false, false => ``if_neg
                | true,  true  => ``dif_pos
                | true,  false => ``dif_neg
              return some (← mkAppOptM lemName #[some pClean, some inst, some hPrf, some α, some a, some b])
            catch _ => return none
        if let some prf := prf? then
          iteProofs := iteProofs.push prf
    if !iteProofs.isEmpty then
      stepChanged := true
      anyChanged := true
      let g ← getMainGoal
      let ctorTypes ← collectConstructedTypeNames g
      let accNames ← collectDatatypeAccessorNames g (some ctorTypes)
      let mut st : SimpTheorems ← g.withContext do addAccessorLemmas {} accNames
      for (p, idx) in iteProofs.zipIdx do
        st ← g.withContext do st.add (.other (Name.mkSimple s!"_vrml_ite_val_{idx}")) #[] p
      for c in #[``and_true, ``true_and, ``and_false, ``false_and,
                 ``not_true_eq_false, ``not_false_eq_true, ``imp_false, ``not_not,
                 ``false_implies, ``true_implies] do
        st ← g.withContext do st.addConst c
      let toSimp ← g.withContext do
        let mut ids : Array FVarId := #[]
        for decl in ← getLCtx do
          unless decl.isImplementationDetail do ids := ids.push decl.fvarId
        return ids
      let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
      match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
      | none => replaceMainGoal []; return true
      | some (_, g') => replaceMainGoal [g']
      let _ ← normalizeImpFalse
      if (← getUnsolvedGoals).isEmpty then return true
    if !stepChanged then break
  return anyChanged

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| vrml_reduce_dite_pre) => do
    -- Only run before `vrml_norm` when an `ite`/`dite` guard actually carries
    -- `inUnsignedRange`/`inSignedRange` (e.g. recursive spec `_h_range`), so
    -- ordinary obligations skip this pass in O(1).
    let hasRangeIte ← (← getMainGoal).withContext do
      let hasGuardRange (root : Expr) : Bool := Id.run do
        if !(root.containsConst (fun n => n == ``dite || n == ``ite)) then return false
        if !(root.containsConst (fun n => n == ``Vermilion.inUnsignedRange || n == ``Vermilion.inSignedRange)) then
          return false
        let mut st : Array Expr := #[root]
        let mut steps : Nat := 0
        while st.size > 0 && steps < 4000 do
          steps := steps + 1
          let e := st.back!.cleanupAnnotations
          st := st.pop
          match e.getAppFnArgs with
          | (``dite, #[_, p, _, _, _]) | (``ite, #[_, p, _, _, _]) =>
            if p.containsConst (fun n => n == ``Vermilion.inUnsignedRange || n == ``Vermilion.inSignedRange) then
              return true
          | _ => pure ()
          match e with
          | .app f a => st := (st.push f).push a
          | .lam _ t b _ | .forallE _ t b _ => st := (st.push t).push b
          | .letE _ t v b _ => st := ((st.push t).push v).push b
          | .mdata _ b | .proj _ _ b => st := st.push b
          | _ => pure ()
        return false
      if hasGuardRange (← instantiateMVars (← getMainTarget)) then return true
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if hasGuardRange (← instantiateMVars decl.type) then return true
      return false
    if hasRangeIte then
      let saved ← Tactic.saveState
      let hb ← IO.getNumHeartbeats
      let _ ← tryCatchRuntimeEx
        (withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := hb, maxHeartbeats := 15000 * 1000 }) do
          let _ ← reduceIteAccessors
          pure true)
        (fun _ => do saved.restore; pure false)

open Lean Meta Elab Tactic in
/-- Inject `0 ≤ s.len` (`Vermilion.Seq.len_nonneg s`) for every `Seq` term
whose length appears in the goal/context or any `Seq`-typed local variable
when `0 ≤ s.len` is not already directly in context. Unlocks `len_dropLast`,
`len_subrange`, `index_dropLast` in proof functions without slice bounds. -/
private def injectSeqLenNonneg : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let g ← getMainGoal
  let toAdd ← g.withContext do
    let mut existingLo : Array Expr := #[]
    let mut seqs : Array Expr := #[]
    let mut roots : Array Expr := #[(← instantiateMVars (← g.getType)).cleanupAnnotations]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      roots := roots.push ty
      if ty.isAppOf ``Vermilion.Seq && seqs.size < 8 then
        let fv := mkFVar decl.fvarId
        unless seqs.any (· == fv) do seqs := seqs.push fv
      -- Track already-present `0 ≤ s.len` facts
      let mut work : Array Expr := #[ty]
      while work.size > 0 do
        let cur := work.back!.cleanupAnnotations
        work := work.pop
        match cur.getAppFnArgs with
        | (``And, #[a, b]) => work := (work.push a).push b
        | (``LE.le, #[t, _, lhs, rhs]) =>
          if t.cleanupAnnotations.isConstOf ``Int && lhs.cleanupAnnotations.int? == some 0 then
            let rhs := rhs.cleanupAnnotations
            unless existingLo.any (· == rhs) do existingLo := existingLo.push rhs
        | _ => pure ()
    -- Also scan for `Vermilion.Seq.len s` where `s` has no loose bvars
    let mut stack := roots
    let mut steps : Nat := 0
    while stack.size > 0 && steps < 20000 && seqs.size < 8 do
      steps := steps + 1
      let e := stack.back!.cleanupAnnotations
      stack := stack.pop
      match e.getAppFnArgs with
      | (``Vermilion.Seq.len, #[_, s]) =>
        let s := s.cleanupAnnotations
        if !s.hasLooseBVars && !seqs.any (· == s) then
          seqs := seqs.push s
      | _ => pure ()
      match e with
      | .app f a => stack := (stack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    let mut out : Array (Expr × Expr) := #[]
    for s in seqs do
      try
        let lenE ← mkAppM ``Vermilion.Seq.len #[s]
        if existingLo.any (· == lenE) then continue
        let prf ← mkAppM ``Vermilion.Seq.len_nonneg #[s]
        let prop ← inferType prf
        out := out.push (prop, prf)
      catch _ => pure ()
    return out
  for ((prop, prf), idx) in toAdd.zipIdx do
    let g ← getMainGoal
    let g' ← g.assert (Name.mkSimple s!"_vrml_len_nn_{idx}") prop prf
    let (_, g'') ← g'.intro1
    replaceMainGoal [g'']

open Lean Meta Elab Tactic in
/-- Collapse in-range `a % m` (and `Vermilion.emod a m`) clips and nonzero-literal
`Vermilion.ediv x k` across hypotheses and goal in O(unique terms) time:
1. Reduces literal `%` via `Int.reduceMod` and `Vermilion.ediv x k` (`k ≠ 0`) via
   `Vermilion.ediv_of_ne_zero`.
2. Direct-hypothesis O(1) fast path: extracts `(0 ≤ e)` and `(e < k)` / `(e ≤ k)`
   from context (walking through `And`s) — including direct O(1) propagation
   through `a / k` for positive literals `k` — and synthesizes `Int.emod_eq_of_lt`
   proofs with ZERO `omega` calls!
3. Deduplicated bounded `omega` fallback (at most 6 unique non-`Seq.index` terms)
   when `allowOmega = true`. -/
private def collapseInRangeEmods (allowOmega : Bool := true) (doReduceMod : Bool := true) : TacticM Unit := do
  if doReduceMod then
    evalTactic (← `(tactic| try simp only [Int.reduceMod] at *))
    if (← getUnsolvedGoals).isEmpty then return
  for _ in List.range 4 do
    if (← getUnsolvedGoals).isEmpty then return
    let g ← getMainGoal
    let (eqProofs, changed) ← g.withContext do
      -- 1. Collect direct `0 ≤ e` and `e < bound` / `e ≤ bound` proofs (splitting `And`s)
      -- `hiBounds`: `(e, isLe, boundVal?, boundExpr, prf)` — supports both literal AND symbolic bounds (`Vermilion.usizeMod`)!
      let mut loBounds : Array (Expr × Expr) := #[]
      let mut hiBounds : Array (Expr × Bool × Option Int × Expr × Expr) := #[]
      let mut hypWork : Array (Expr × Expr) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        hypWork := hypWork.push ((← instantiateMVars decl.type).cleanupAnnotations, mkFVar decl.fvarId)
      let mut hSteps : Nat := 0
      while hypWork.size > 0 && hSteps < 2000 do
        hSteps := hSteps + 1
        let (ty, prf) := hypWork.back!
        hypWork := hypWork.pop
        match ty.getAppFnArgs with
        | (``And, #[a, b]) =>
          hypWork := hypWork.push (a.cleanupAnnotations, mkApp3 (mkConst ``And.left) a b prf)
          hypWork := hypWork.push (b.cleanupAnnotations, mkApp3 (mkConst ``And.right) a b prf)
        | (``LE.le, #[t, _, lhs, rhs]) =>
          if t.cleanupAnnotations.isConstOf ``Int then
            if lhs.cleanupAnnotations.int? == some 0 then
              let e := rhs.cleanupAnnotations
              unless loBounds.any (·.1 == e) do loBounds := loBounds.push (e, prf)
            else if let some kv := rhs.cleanupAnnotations.int? then
              let e := lhs.cleanupAnnotations
              let strictBound := kv + 1
              unless hiBounds.any (fun x =>
                  x.1 == e && match x.2.2.1 with
                  | some bv => (if x.2.1 then bv + 1 else bv) ≤ strictBound
                  | none => false) do
                hiBounds := hiBounds.push (e, true, some kv, rhs.cleanupAnnotations, prf)
        | (``LT.lt, #[t, _, lhs, rhs]) =>
          if t.cleanupAnnotations.isConstOf ``Int then
            if lhs.cleanupAnnotations.int? == some 0 then
              let e := rhs.cleanupAnnotations
              let lePrf ← mkAppM ``Int.le_of_lt #[prf]
              unless loBounds.any (·.1 == e) do loBounds := loBounds.push (e, lePrf)
            else
              let e := lhs.cleanupAnnotations
              let r := rhs.cleanupAnnotations
              if let some kv := r.int? then
                unless hiBounds.any (fun x =>
                    x.1 == e && match x.2.2.1 with
                    | some bv => (if x.2.1 then bv + 1 else bv) ≤ kv
                    | none => false) do
                  hiBounds := hiBounds.push (e, false, some kv, r, prf)
              else
                -- Symbolic strict upper bound (e.g. `e < Vermilion.usizeMod`)
                unless hiBounds.any (fun x => x.1 == e && !x.2.1 && x.2.2.2.1 == r) do
                  hiBounds := hiBounds.push (e, false, none, r, prf)
        | _ => pure ()
      -- 2. Scan goal + context for unique `(isVrml, lhs, m, mv?)` mod terms AND `Vermilion.ediv x k`
      let mut roots : Array Expr := #[(← instantiateMVars (← g.getType)).cleanupAnnotations]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          roots := roots.push (← instantiateMVars decl.type).cleanupAnnotations
      let mut modTerms : Array (Bool × Expr × Expr × Option Int) := #[]
      let mut edivTerms : Array (Expr × Expr) := #[]
      let mut stack := roots
      let mut steps : Nat := 0
      while stack.size > 0 && steps < 40000 do
        steps := steps + 1
        let e := stack.back!.cleanupAnnotations
        stack := stack.pop
        match e.getAppFnArgs with
        | (``Vermilion.ediv, #[lhs, k]) =>
          let lhs := lhs.cleanupAnnotations
          let k := k.cleanupAnnotations
          if !lhs.hasLooseBVars then
            if let some kv := k.int? then
              if kv ≠ 0 then
                unless edivTerms.any (fun x => x.1 == lhs && x.2 == k) do
                  edivTerms := edivTerms.push (lhs, k)
        | (``HMod.hMod, #[t1, t2, t3, _, lhs, m]) =>
          if t1.cleanupAnnotations.isConstOf ``Int && t2.cleanupAnnotations.isConstOf ``Int &&
             t3.cleanupAnnotations.isConstOf ``Int then
            let lhs := lhs.cleanupAnnotations
            let m := m.cleanupAnnotations
            if !lhs.hasLooseBVars && !m.hasLooseBVars && lhs.int?.isNone then
              let mv? := m.int?
              let posOk := match mv? with | some mv => decide (mv > 0) | none => true
              if posOk then
                unless modTerms.any (fun x => !x.1 && x.2.1 == lhs && x.2.2.1 == m) do
                  modTerms := modTerms.push (false, lhs, m, mv?)
        | (``Vermilion.emod, #[lhs, m]) =>
          let lhs := lhs.cleanupAnnotations
          let m := m.cleanupAnnotations
          if !lhs.hasLooseBVars && !m.hasLooseBVars && lhs.int?.isNone then
            let mv? := m.int?
            let posOk := match mv? with | some mv => decide (mv > 0) | none => true
            if posOk then
              unless modTerms.any (fun x => x.1 && x.2.1 == lhs && x.2.2.1 == m) do
                modTerms := modTerms.push (true, lhs, m, mv?)
        | _ => pure ()
        match e with
        | .app f a => stack := (stack.push f).push a
        | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
        | .letE _ t v b _ => stack := ((stack.push t).push v).push b
        | .mdata _ b | .proj _ _ b => stack := stack.push b
        | _ => pure ()
      -- 3. Synthesize `Vermilion.ediv lhs k = lhs / k` and `lhs % m = lhs` proofs
      let mut proofs : Array Expr := #[]
      for (lhs, k) in edivTerms do
        try
          let neZero ← mkDecideProof (← mkAppM ``Ne #[k, mkIntLit 0])
          let prf ← mkAppM ``Vermilion.ediv_of_ne_zero #[lhs, neZero]
          proofs := proofs.push prf
        catch _ => pure ()
      let getDirectBounds (expr : Expr) (m : Expr) (mv? : Option Int) : MetaM (Option (Expr × Expr)) := do
        let hLo? : Option Expr := (loBounds.find? (·.1 == expr)).map (·.2)
        let mut hLt? : Option Expr := none
        -- Exact symbolic match `expr < m` (e.g. `expr < Vermilion.usizeMod`)
        if let some (_, _, _, _, hHi) := hiBounds.find? (fun x =>
            x.1 == expr && !x.2.1 && x.2.2.2.1 == m) then
          hLt? := some hHi
        else if let some mv := mv? then
          if let some (_, isLe, some bv, bExpr, hHi) := hiBounds.find? (fun x =>
              x.1 == expr && match x.2.2.1 with
              | some bv => if x.2.1 then bv < mv else bv ≤ mv
              | none => false) then
            if isLe then
              try
                let ltGoal ← mkAppM ``LT.lt #[bExpr, m]
                let hLtC ← mkDecideProof ltGoal
                hLt? := some (← mkAppM ``Int.lt_of_le_of_lt #[hHi, hLtC])
              catch _ => pure ()
            else if bv == mv then
              hLt? := some hHi
            else
              try
                let leGoal ← mkAppM ``LE.le #[bExpr, m]
                let hLe ← mkDecideProof leGoal
                hLt? := some (← mkAppM ``Int.lt_of_lt_of_le #[hHi, hLe])
              catch _ => pure ()
        match hLo?, hLt? with
        | some hLo, some hLt => return some (hLo, hLt)
        | _, _ => return none
      let mut omegaBudget : Nat := 6
      for (isVrml, lhs, m, mv?) in modTerms do
        let mut bounds? ← getDirectBounds lhs m mv?
        -- O(1) propagation through `a / k` for positive literal `k`
        if bounds?.isNone then
          match lhs.getAppFnArgs with
          | (``HDiv.hDiv, #[t1, t2, t3, _, a, k]) =>
            if t1.cleanupAnnotations.isConstOf ``Int && t2.cleanupAnnotations.isConstOf ``Int &&
               t3.cleanupAnnotations.isConstOf ``Int then
              let a := a.cleanupAnnotations
              let k := k.cleanupAnnotations
              if let some kv := k.int? then
                if kv > 0 then
                  if let some (hLoA, hLtA) ← getDirectBounds a m mv? then
                    try
                      let hPosK ← mkDecideProof (← mkAppM ``LT.lt #[mkIntLit 0, k])
                      let hLoD ← mkAppM ``ediv_nonneg_of_nonneg_pos #[hLoA, hPosK]
                      let hLtD ← mkAppM ``ediv_lt_of_lt_pos #[hLoA, hLtA, hPosK]
                      bounds? := some (hLoD, hLtD)
                    catch _ => pure ()
          | _ => pure ()
        let mut eqPrf? : Option Expr := none
        if let some (hLo, hLt) := bounds? then
          try
            if isVrml then
              eqPrf? := some (← mkAppM ``vrml_emod_eq_of_lt #[hLo, hLt])
            else
              eqPrf? := some (← mkAppM ``Int.emod_eq_of_lt #[hLo, hLt])
          catch _ => pure ()
        else if allowOmega && omegaBudget > 0 && !lhs.isAppOf ``Vermilion.Seq.index then
          omegaBudget := omegaBudget - 1
          let origGoals ← getGoals
          let saved ← Tactic.saveState
          let res ← tryCatchRuntimeEx (do
            let zeroE := mkIntLit 0
            let leTy ← mkAppM ``LE.le #[zeroE, lhs]
            let ltTy ← mkAppM ``LT.lt #[lhs, m]
            let conjTy := mkAnd leTy ltTy
            let mvar ← mkFreshExprMVar conjTy
            setGoals [mvar.mvarId!]
            let ok ← tryFastOmega
            if ok && (← getUnsolvedGoals).isEmpty then
              let prf ← instantiateMVars mvar
              setGoals origGoals
              let hLo := mkApp3 (mkConst ``And.left) leTy ltTy prf
              let hLt := mkApp3 (mkConst ``And.right) leTy ltTy prf
              if isVrml then
                return some (← mkAppM ``vrml_emod_eq_of_lt #[hLo, hLt])
              else
                return some (← mkAppM ``Int.emod_eq_of_lt #[hLo, hLt])
            else
              saved.restore
              return none)
            (fun _ => do saved.restore; return none)
          eqPrf? := res
        if let some eqPrf := eqPrf? then
          proofs := proofs.push eqPrf
      pure (proofs, !proofs.isEmpty)
    if !changed then break
    let g ← getMainGoal
    let mut st : SimpTheorems := {}
    for (p, idx) in eqProofs.zipIdx do
      st ← g.withContext do st.add (.other (Name.mkSimple s!"_vrml_emod_{idx}")) #[] p
    let toSimp ← g.withContext do
      let mut ids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do ids := ids.push decl.fvarId
      return ids
    let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
    match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
    | none => replaceMainGoal []; return
    | some (_, g') => replaceMainGoal [g']
    evalTactic (← `(tactic| try simp only [Int.reduceMod] at *))

open Lean Meta Elab Tactic in
/-- Propagate bare local `Prop` facts (`h : p` or `h : ¬ p` where `p` is a
`Prop` local fvar such as a boolean call-result `tmp_`) into all `↔`/`→`
hypotheses and the goal, then split exposed conjunctions. Runs in O(n) without
invoking `simp_all`'s full fixpoint loop. -/
private def propagateBarePropHyps : TacticM Bool := do
  let g ← getMainGoal
  let propFVars ← g.withContext do
    let mut out : Array FVarId := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      let isBarePropFVar (e : Expr) : MetaM Bool := do
        match e.cleanupAnnotations with
        | .fvar fid =>
          let d ← fid.getDecl
          return (← instantiateMVars d.type).cleanupAnnotations.isProp
        | _ => return false
      if ← isBarePropFVar ty then
        out := out.push decl.fvarId
      else
        match ty.getAppFnArgs with
        | (``Not, #[inner]) =>
          if ← isBarePropFVar inner then
            out := out.push decl.fvarId
        | _ => pure ()
    return out
  if propFVars.isEmpty then return false
  let terms ← g.withContext do
    propFVars.mapM fun fid => do
      let t ← Lean.PrettyPrinter.delab (mkFVar fid)
      `(Lean.Parser.Tactic.simpLemma| $t:term)
  let sep : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," :=
    Syntax.TSepArray.ofElems (terms.map fun s => ⟨s.raw⟩)
  evalTactic (← `(tactic|
    try simp only [$sep,*,
      true_iff, iff_true, false_iff, iff_false,
      true_implies, false_implies, not_true_eq_false, not_false_eq_true,
      and_true, true_and, and_false, false_and, iff_self] at *))
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  return true

open Lean Meta Elab Tactic in
/-- Fast conditional splitter that avoids `simp_all`'s fixpoint overhead on
large `match Result`/`Option` goals and quantified loop contexts: splits `if`s,
reduces only constructed datatypes' `is_*`/`get_*` predicates, propositional
connectives, and `emod` chains via pure `omega`, then closes branches with
`assumption`/`omega`/`tauto`. -/
private def runFastSplitIfs (splitHyps : Bool) : TacticM Unit := do
  evalTactic (← `(tactic| try intros))
  let g0 ← getMainGoal
  let ctorTypes ← collectConstructedTypeNames g0
  let accNames ← collectDatatypeAccessorNames g0 (some ctorTypes)
  -- Prebuild `Simp.Context` once (zero repeated syntax elaboration).
  let accCtx ← g0.withContext do
    let mut st : SimpTheorems ← addAccessorLemmas {} accNames
    for c in #[``and_true, ``true_and, ``and_false, ``false_and,
               ``not_true_eq_false, ``not_false_eq_true,
               ``false_implies, ``true_implies, ``not_not, ``forall_const,
               ``iff_true, ``true_iff, ``iff_false, ``false_iff, ``iff_self] do
      st ← st.addConst c
    Simp.mkContext { failIfUnchanged := false } #[st]
  let simpTargetOnly : TacticM Unit := do
    let g ← getMainGoal
    match (← simpGoal g accCtx (simplifyTarget := true) (fvarIdsToSimp := #[])).1 with
    | none => replaceMainGoal []
    | some (_, g') => replaceMainGoal [g']
  let simpAllWithAcc : TacticM Unit := do
    let g ← getMainGoal
    let toSimp ← g.withContext do
      let mut ids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do ids := ids.push decl.fvarId
      return ids
    match (← simpGoal g accCtx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
    | none => replaceMainGoal []
    | some (_, g') => replaceMainGoal [g']
  -- Reduce constructed struct/Result/Option projections on the target FIRST so
  -- unused struct fields carrying duplicated `iteP` terms vanish before `split_ifs`.
  if !accNames.isEmpty then
    simpTargetOnly
    if (← getUnsolvedGoals).isEmpty then return
  -- Collapse algebraic `is_Some`/`is_None` over `ite` (`checked_add`, etc.)
  -- and direct-hypothesis in-range `%` clips BEFORE `split_ifs` so
  -- conditions canonicalize identically across hypotheses and target without
  -- spawning dead branches.
  let _ ← reduceIteAccessors
  if (← getUnsolvedGoals).isEmpty then return
  collapseInRangeEmods (allowOmega := false)
  if (← getUnsolvedGoals).isEmpty then return
  if splitHyps then
    evalTactic (← `(tactic| try split_ifs at *))
  else
    evalTactic (← `(tactic| try split_ifs))
  let closeIfFalseHyp : TacticM Unit := do
    let g ← getMainGoal
    let falseFVar? ← g.withContext do
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if (← instantiateMVars decl.type).cleanupAnnotations.isConstOf ``False then
          return some decl.fvarId
      return none
    if let some fid := falseFVar? then
      let prf ← g.withContext do mkAppM ``False.elim #[mkFVar fid]
      g.assign prf
      replaceMainGoal []
  let mut gAfterSimp : List MVarId := []
  for g in (← getGoals) do
    setGoals [g]
    simpAllWithAcc
    if (← getUnsolvedGoals).isEmpty then continue
    closeIfFalseHyp
    gAfterSimp := gAfterSimp ++ (← getGoals)
  setGoals gAfterSimp
  if (← getUnsolvedGoals).isEmpty then return
  let mut gAfterImp : List MVarId := []
  for g in (← getGoals) do
    setGoals [g]
    let _ ← normalizeImpFalse
    closeIfFalseHyp
    gAfterImp := gAfterImp ++ (← getGoals)
  setGoals gAfterImp
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic| all_goals try casesm* _ ∧ _))
  let goals ← getGoals
  let mut remaining : List MVarId := []
  for g in goals do
    setGoals [g]
    collapseInRangeEmods (allowOmega := true) (doReduceMod := false)
    if (← getUnsolvedGoals).isEmpty then continue
    evalTactic (← `(tactic|
      try simp (disch := omega) only [
        Vermilion.emod_of_ne_zero, Vermilion.emod_emod_of_le] at *))
    if (← getUnsolvedGoals).isEmpty then continue
    -- Propagate chained `¬ tmp3 → ¬ tmp2 → ¬ tmp1` boolean short-circuit guards
    -- stopping immediately once fixed-point is reached.
    for _ in List.range 4 do
      let c1 ← normalizeImpFalse
      let c2 ← propagateBarePropHyps
      if (← getUnsolvedGoals).isEmpty then break
      if !c1 && !c2 then break
    if (← getUnsolvedGoals).isEmpty then continue
    -- Propagate simple `is_Some tmp` / `¬ is_Some tmp` facts into call ensures
    -- (deduplicated by type so duplicate `else_*_assume_*` facts aren't added twice)
    let isPredHyps ← (← getMainGoal).withContext do
      let mut out : Array FVarId := #[]
      let mut seenTy : Array Expr := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        let isPredApp (e : Expr) : Bool :=
          match e.cleanupAnnotations.getAppFn with
          | .const (.str _ s) _ => s.startsWith "is_"
          | _ => false
        let keep :=
          if isPredApp ty then true
          else match ty.getAppFnArgs with
            | (``Not, #[inner]) => isPredApp inner
            | _ => false
        if keep && !seenTy.any (· == ty) then
          seenTy := seenTy.push ty
          out := out.push decl.fvarId
      return out
    if !isPredHyps.isEmpty then
      simpOtherHypsWith isPredHyps #[
        ``true_iff, ``iff_true, ``false_iff, ``iff_false,
        ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true,
        ``and_true, ``true_and, ``and_false, ``false_and, ``iff_self]
      if (← getUnsolvedGoals).isEmpty then continue
      evalTactic (← `(tactic| try casesm* _ ∧ _))
    -- Drop `True`, unrelated `Vermilion.Bits.*`, and `∀` hypotheses ONCE
    -- before splitting the goal's conjunctions so `omega` never scans them
    -- on every conjunct.
    let gPre ← getMainGoal
    let preClear ← gPre.withContext do
      let tgt := (← instantiateMVars (← gPre.getType)).cleanupAnnotations
      let hasBits (e : Expr) : Bool :=
        e.containsConst fun n => n.toString.startsWith "Vermilion.Bits."
      let tgtHasBits := hasBits tgt
      let tgtHasForall := tgt.isForall && !tgt.isArrow
      let mut clearIds : Array FVarId := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if ty.isConstOf ``True || (!tgtHasBits && hasBits ty) ||
           (!tgtHasForall && ty.isForall && !ty.isArrow) then
          clearIds := clearIds.push decl.fvarId
      return clearIds
    let mut gCleared := gPre
    for cid in preClear do
      gCleared ← gCleared.tryClear cid
    replaceMainGoal [gCleared]
    evalTactic (← `(tactic| repeat' apply And.intro))
    -- Fast syntactic exact-match closer: closes `h : P ⊢ P` in O(n).
    let mut postExact : List MVarId := []
    for sg in (← getGoals) do
      setGoals [sg]
      let exactFVar? ← sg.withContext do
        let tgt := (← instantiateMVars (← sg.getType)).cleanupAnnotations
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          if (← instantiateMVars decl.type).cleanupAnnotations == tgt then
            return some decl.fvarId
        return none
      if let some fid := exactFVar? then
        sg.assign (mkFVar fid)
      else
        postExact := postExact ++ [sg]
    setGoals postExact
    if (← getUnsolvedGoals).isEmpty then continue
    evalTactic (← `(tactic|
      all_goals first
        | rfl
        | omega
        | (try intros; first | rfl | omega | assumption)
        | assumption
        | tauto))
    remaining := remaining ++ (← getGoals)
  setGoals remaining

elab "vrml_split_ifs_fast" : tactic => runFastSplitIfs false
elab "vrml_split_ifs_hyps_fast" : tactic => runFastSplitIfs true

open Lean Meta Elab Tactic in
/-- Case-split small-constructor datatype variables (`Result`, `Option`, tuples)
that appear as scrutinees of `is_*`/`get_*` predicates in branch-join
hypotheses, simplify only those predicates/accessors and boolean connectives
(avoiding `simp_all` blowup on large contract conjuncts), substitute linear
definitions, collapse in-range `emod` clips, and close each live branch. -/
elab "vrml_datatype_cases" : tactic => do
  let env ← getEnv
  -- Step 1: collect up to 3 two-constructor inductive locals (Result/Option)
  -- that appear inside an `is_*`/`get_*` application in HYPOTHESES, skipping
  -- branch-join output variables pinned by `v = rhs` equations so actual match
  -- scrutinees are prioritized.
  let splitFVars ← (← getMainGoal).withContext do
    let g ← getMainGoal
    let mut usedInHypPred : Array FVarId := #[]
    let mut usedInGoalPred : Array FVarId := #[]
    let mut eqLhsVars : Array FVarId := #[]
    let scanPreds (roots : Array Expr) : Array FVarId := Id.run do
      let mut out : Array FVarId := #[]
      let mut stack := roots
      let mut steps : Nat := 0
      while stack.size > 0 && steps < 40000 do
        steps := steps + 1
        let e := stack.back!.cleanupAnnotations
        stack := stack.pop
        let fn := e.getAppFn
        if let .const (.str _ s) _ := fn then
          if s.startsWith "is_" || s.startsWith "get_" then
            if let some arg := e.getAppArgs.back? then
              if let .fvar fid := arg.cleanupAnnotations then
                unless out.contains fid do out := out.push fid
        match e with
        | .app f a => stack := (stack.push f).push a
        | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
        | .letE _ t v b _ => stack := ((stack.push t).push v).push b
        | .mdata _ b | .proj _ _ b => stack := stack.push b
        | _ => pure ()
      return out
    let mut hypRoots : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      hypRoots := hypRoots.push ty
      -- Record bare `v = rhs` targets even under implication chains
      let mut cur := ty
      while cur.isArrow do
        cur := cur.bindingBody!.cleanupAnnotations
      match cur.getAppFnArgs with
      | (``Eq, #[_, lhs, _]) =>
        if let .fvar fid := lhs.cleanupAnnotations then
          unless eqLhsVars.contains fid do eqLhsVars := eqLhsVars.push fid
      | _ => pure ()
    usedInHypPred := scanPreds hypRoots
    usedInGoalPred := scanPreds #[(← g.getType)]
    let isSmallEnum (ind : InductiveVal) : Bool :=
      ind.ctors.length >= 2 && ind.ctors.length <= 16
    let isNullaryInd (ind : InductiveVal) : Bool :=
      ind.ctors.all fun ctorName =>
        match env.find? ctorName with
        | some (.ctorInfo ci) => ci.numFields == 0
        | _ => false
    let mut targets : Array FVarId := #[]
    let mut branchProd : Nat := 1
    -- Priority 1: small-enum / 2-ctor scrutinees used in hypotheses and NOT pinned by `v = rhs`
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      if eqLhsVars.contains decl.fvarId then continue
      unless usedInHypPred.contains decl.fvarId do continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let .const indName _ := ty.getAppFn then
        if let some (.inductInfo ind) := env.find? indName then
          let cap := if isNullaryInd ind then 100 else 32
          if isSmallEnum ind && targets.size < 3 && branchProd * ind.ctors.length <= cap then
            targets := targets.push decl.fvarId
            branchProd := branchProd * ind.ctors.length
    -- Priority 1b: also include unpinned scrutinees referenced directly in the
    -- goal (e.g. `Result` return variable `tmp__2` from `?` `from_residual`
    -- which is NOT pinned by `tmp__2 = rhs`), staying within the branch cap.
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      if eqLhsVars.contains decl.fvarId then continue
      if targets.contains decl.fvarId then continue
      unless usedInGoalPred.contains decl.fvarId do continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let .const indName _ := ty.getAppFn then
        if let some (.inductInfo ind) := env.find? indName then
          let cap := if isNullaryInd ind then 100 else 16
          if isSmallEnum ind && targets.size < 3 && branchProd * ind.ctors.length <= cap then
            targets := targets.push decl.fvarId
            branchProd := branchProd * ind.ctors.length
    -- Priority 2: fallback to pinned scrutinees ONLY if nothing unpinned was found.
    if targets.isEmpty then
      for decl in ← getLCtx do
        if decl.isImplementationDetail || decl.isLet then continue
        unless usedInHypPred.contains decl.fvarId || usedInGoalPred.contains decl.fvarId do continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if let .const indName _ := ty.getAppFn then
          if let some (.inductInfo ind) := env.find? indName then
            let cap := if isNullaryInd ind then 100 else 16
            if isSmallEnum ind && targets.size < 3 && branchProd * ind.ctors.length <= cap then
              targets := targets.push decl.fvarId
              branchProd := branchProd * ind.ctors.length
    return targets
  if splitFVars.isEmpty then
    throwError "datatype_cases: no small-enum datatype scrutinees to split"
  -- Precompute `is_*`/`get_*` simp lemmas ONLY for the datatypes we actually
  -- split (and constructed types + any enum types whose `is_*` predicates
  -- appear in hypotheses/goal, so inner error-enum payloads reduce cleanly).
  let splitTypeNames ← (← getMainGoal).withContext do
    let mut out : Array Name ← collectConstructedTypeNames (← getMainGoal)
    for fid in splitFVars do
      let decl ← fid.getDecl
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let .const indName _ := ty.getAppFn then
        unless out.contains indName do out := out.push indName
        -- Include payload enum types of `Result`/`Option` (e.g. `SipLoaderError`)
        for arg in ty.getAppArgs do
          if let .const argInd _ := arg.cleanupAnnotations.getAppFn then
            if let some (.inductInfo ind) := env.find? argInd then
              if ind.ctors.length >= 2 && ind.ctors.length <= 16 then
                unless out.contains argInd do out := out.push argInd
    return out
  let accNames ← collectDatatypeAccessorNames (← getMainGoal) (some splitTypeNames)
  -- Prebuild `Simp.Context` ONCE for all split branches (avoids re-elaborating
  -- `simp only [$accSep,*]` on every branch). Include `ite_true`/`ite_false`/
  -- `dite_true`/`dite_false` so Rust `?` (`ControlFlow.Break` / `Continue`
  -- inside `iteP`) collapses immediately when `Result` splits.
  let pruneCtx ← (← getMainGoal).withContext do
    let mut st : SimpTheorems ← addAccessorLemmas {} accNames
    for c in #[``and_true, ``true_and, ``and_false, ``false_and,
               ``not_true_eq_false, ``not_false_eq_true,
               ``false_implies, ``true_implies, ``not_not, ``forall_const,
               ``iff_true, ``true_iff, ``iff_false, ``false_iff, ``iff_self,
               ``ite_true, ``ite_false, ``dite_true, ``dite_false,
               ``or_true, ``true_or, ``or_false, ``false_or] do
      st ← st.addConst c
    Simp.mkContext { failIfUnchanged := false } #[st]
  let closeIfFalseHyp : TacticM Unit := do
    let g ← getMainGoal
    let falseFVar? ← g.withContext do
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if (← instantiateMVars decl.type).cleanupAnnotations.isConstOf ``False then
          return some decl.fvarId
      return none
    if let some fid := falseFVar? then
      let prf ← g.withContext do
        mkAppM ``False.elim #[mkFVar fid]
      g.assign prf
      replaceMainGoal []
  let runPruneOne : TacticM Unit := do
    let g ← getMainGoal
    let toSimp ← g.withContext do
      let mut ids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do ids := ids.push decl.fvarId
      return ids
    match (← simpGoal g pruneCtx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
    | none => replaceMainGoal []
    | some (_, g') =>
      replaceMainGoal [g']
      closeIfFalseHyp
  let runPruneAll : TacticM Unit := do
    let mut out : List MVarId := []
    for g in (← getGoals) do
      setGoals [g]
      runPruneOne
      out := out ++ (← getGoals)
    setGoals out
  for fid in splitFVars do
    let goals ← getGoals
    let mut nextGoals : List MVarId := []
    for g in goals do
      let hasFVar ← g.withContext do
        return (← getLCtx).contains fid
      if hasFVar then
        let subgoals ← g.cases fid
        for sg in subgoals do
          setGoals [sg.mvarId]
          runPruneOne
          nextGoals := nextGoals ++ (← getGoals)
      else
        nextGoals := nextGoals ++ [g]
    setGoals nextGoals
  -- Step 2: on each remaining live branch, unpack 1-constructor tuples,
  -- split `∧`, collapse `emod`, rewrite linear sum equalities + `subst_vars`,
  -- and close.
  let goals ← getGoals
  let mut remaining : List MVarId := []
  for g in goals do
    setGoals [g]
    -- Unpack 1-constructor tuple payloads (`vermilion.tuple_*`)
    let tupleFVars ← (← getMainGoal).withContext do
      let mut ts : Array FVarId := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail || decl.isLet then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if let .const indName _ := ty.getAppFn then
          if indName.toString.startsWith "vermilion.tuple_" then
            if let some (.inductInfo ind) := env.find? indName then
              if ind.ctors.length == 1 then
                ts := ts.push decl.fvarId
      return ts
    for tfid in tupleFVars do
      let curGoals ← getGoals
      let mut nxt : List MVarId := []
      for cg in curGoals do
        let has ← cg.withContext do return (← getLCtx).contains tfid
        if has then
          let sgs ← cg.cases tfid
          nxt := nxt ++ (sgs.toList.map (·.mvarId))
        else
          nxt := nxt ++ [cg]
      setGoals nxt
    runPruneAll
    if (← getUnsolvedGoals).isEmpty then continue
    evalTactic (← `(tactic| all_goals try casesm* _ ∧ _))
    -- Rewrite any `a + b = rhs` equalities (e.g. `stack_lo + stack_len = rsp + 8`)
    -- before `subst_vars` turns `a + b` into `(rsp - s) + (s + 8)`.
    for cg in (← getGoals) do
      setGoals [cg]
      collapseInRangeEmods (allowOmega := false)
      if (← getUnsolvedGoals).isEmpty then continue
      let sumEqs ← (← getMainGoal).withContext do
        let mut eqs : Array FVarId := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          match ty.getAppFnArgs with
          | (``Eq, #[_, lhs, _]) =>
            if lhs.cleanupAnnotations.isAppOf ``HAdd.hAdd then
              eqs := eqs.push decl.fvarId
          | _ => pure ()
        return eqs
      for eqFid in sumEqs do
        let curG ← getMainGoal
        let ok ← curG.withContext do return (← getLCtx).contains eqFid
        if ok then
          let _ ← tryTactic? do
            let curG ← getMainGoal
            let eqTerm ← curG.withContext do
              Lean.PrettyPrinter.delab (mkFVar eqFid)
            evalTactic (← `(tactic| simp only [$eqTerm:term] at *))
      evalTactic (← `(tactic| try subst_vars))
      runPruneAll
      if (← getUnsolvedGoals).isEmpty then continue
      -- Split up to 1 newly-exposed nullary small-enum payload (e.g. an error
      -- enum `e : SipLoaderError` after `Result` splitting + `subst_vars`) ONLY
      -- on subgoals that do not already close directly via negation/propositional
      -- contradiction (avoids multiplying into 9+ branches when `¬ A ⊢ ¬ (A ∧ B)`).
      let allowPayloadSplit := (← getGoals).length <= 4
      let mut postPayload : List MVarId := []
      for pg in (← getGoals) do
        setGoals [pg]
        let alreadyClosed ← tryTactic? (do
          evalTactic (← `(tactic| first | omega | assumption | contradiction))
          if !(← getUnsolvedGoals).isEmpty then throwError "open")
        if alreadyClosed.isSome && (← getUnsolvedGoals).isEmpty then continue
        let quickNegClosed ← tryTactic? (do
          let tgt0 ← (← getMainGoal).withContext do
            return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
          if !tgt0.isAppOf ``Not && !tgt0.isArrow then throwError "not neg"
          evalTactic (← `(tactic| intro _h_pre))
          evalTactic (← `(tactic| try casesm* _ ∧ _))
          let ok0 ← tryTactic? (evalTactic (← `(tactic| first | contradiction | omega | assumption)))
          if ok0.isSome && (← getUnsolvedGoals).isEmpty then return
          let tgt1 ← (← getMainGoal).withContext do
            return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
          if !tgt1.isConstOf ``False then throwError "not false"
          let negHyps ← (← getMainGoal).withContext do
            let mut out : Array FVarId := #[]
            for decl in ← getLCtx do
              if decl.isImplementationDetail then continue
              let ty := (← instantiateMVars decl.type).cleanupAnnotations
              match ty.getAppFnArgs with
              | (``Not, _) => out := out.push decl.fvarId
              | _ =>
                if let .forallE _ _ body _ := ty then
                  if !body.hasLooseBVar 0 && body.cleanupAnnotations.isConstOf ``False then
                    out := out.push decl.fvarId
            return out
          for nh in negHyps do
            let saved ← Tactic.saveState
            let ok ← tryCatchRuntimeEx (do
              let subgs ← (← getMainGoal).apply (mkFVar nh)
              setGoals subgs
              evalTactic (← `(tactic| all_goals repeat' apply And.intro))
              evalTactic (← `(tactic| all_goals first | assumption | omega))
              return (← getUnsolvedGoals).isEmpty)
              (fun _ => do saved.restore; return false)
            if ok then return
            saved.restore
          throwError "not closed")
        if quickNegClosed.isSome && (← getUnsolvedGoals).isEmpty then continue
        let pg ← getMainGoal
        let payloadEnum? ← if !allowPayloadSplit then pure none else pg.withContext do
          let mut roots : Array Expr := #[(← instantiateMVars (← pg.getType)).cleanupAnnotations]
          for decl in ← getLCtx do
            unless decl.isImplementationDetail do
              roots := roots.push (← instantiateMVars decl.type).cleanupAnnotations
          let mut predFVars : Array FVarId := #[]
          let mut st := roots
          let mut steps : Nat := 0
          while st.size > 0 && steps < 10000 do
            steps := steps + 1
            let e := st.back!.cleanupAnnotations
            st := st.pop
            if let .const (.str _ s) _ := e.getAppFn then
              if s.startsWith "is_" then
                if let some arg := e.getAppArgs.back? then
                  if let .fvar fid := arg.cleanupAnnotations then
                    unless predFVars.contains fid do predFVars := predFVars.push fid
            match e with
            | .app f a => st := (st.push f).push a
            | .lam _ t b _ | .forallE _ t b _ => st := (st.push t).push b
            | .letE _ t v b _ => st := ((st.push t).push v).push b
            | .mdata _ b | .proj _ _ b => st := st.push b
            | _ => pure ()
          for decl in ← getLCtx do
            if decl.isImplementationDetail || decl.isLet then continue
            unless predFVars.contains decl.fvarId do continue
            let ty := (← instantiateMVars decl.type).cleanupAnnotations
            if let .const indName _ := ty.getAppFn then
              if let some (.inductInfo ind) := env.find? indName then
                if ind.ctors.length >= 2 && ind.ctors.length <= 16 &&
                   (ind.ctors.all fun cn => match env.find? cn with | some (.ctorInfo ci) => ci.numFields == 0 | _ => false) then
                  return some decl.fvarId
          return none
        if let some efid := payloadEnum? then
          let sgs ← pg.cases efid
          for sg in sgs do
            setGoals [sg.mvarId]
            runPruneOne
            postPayload := postPayload ++ (← getGoals)
        else
          postPayload := postPayload ++ [pg]
      setGoals postPayload
      if (← getUnsolvedGoals).isEmpty then continue
      evalTactic (← `(tactic| all_goals try casesm* _ ∧ _))
      let _ ← normalizeImpFalse
      let _ ← propagateBarePropHyps
      if (← getUnsolvedGoals).isEmpty then continue
      -- If a branch join left a complementary `P → ...` / `(¬ P) → ...`
      -- condition (e.g. `if cond { Ok(true) } else { Ok(false) }`), split on
      -- up to 1 such `P` so both branch assignments (`tmp_ = Ok ...`) fire.
      let branchCond? ← (← getMainGoal).withContext do
        let mut posAnts : Array Expr := #[]
        let mut negAnts : Array Expr := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          if !ty.isArrow then continue
          let ant := ty.bindingDomain!.cleanupAnnotations
          let body := ty.bindingBody!.cleanupAnnotations
          if body.isConstOf ``False then continue
          match ant.getAppFnArgs with
          | (``Not, #[inner]) =>
            let inner := inner.cleanupAnnotations
            unless negAnts.any (· == inner) do negAnts := negAnts.push inner
          | _ =>
            unless posAnts.any (· == ant) do posAnts := posAnts.push ant
        for p in posAnts do
          if negAnts.any (· == p) then
            return some p
        return none
      if let some condExpr := branchCond? then
        let stx ← (← getMainGoal).withContext do Lean.PrettyPrinter.delab condExpr
        evalTactic (← `(tactic| try by_cases _vrml_dc_br : $stx))
        let mut brGoals : List MVarId := []
        for bg in (← getGoals) do
          setGoals [bg]
          let keepFVars ← bg.withContext do
            let mut ks : Array FVarId := #[]
            for decl in ← getLCtx do
              if decl.userName.eraseMacroScopes == `_vrml_dc_br then
                ks := ks.push decl.fvarId
            return ks
          if !keepFVars.isEmpty then
            simpOtherHypsWith keepFVars #[
              ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true,
              ``and_true, ``true_and, ``and_false, ``false_and]
          brGoals := brGoals ++ (← getGoals)
        setGoals brGoals
        evalTactic (← `(tactic| all_goals try subst_vars))
        runPruneAll
        evalTactic (← `(tactic| all_goals try casesm* _ ∧ _))
      if (← getUnsolvedGoals).isEmpty then continue
      evalTactic (← `(tactic| all_goals repeat' apply And.intro))
      -- Close each subgoal cheaply before falling back to `tauto`/`grind`:
      -- for `¬ (...)` / `False` goals, try discharging any `h : ¬ (A ∧ ...)`
      -- directly by `apply h; repeat' apply And.intro; omega/assumption` and
      -- any `h : ∀ x : Int, ...` by instantiating at local `Int` vars.
      let mut subRem : List MVarId := []
      for sg in (← getGoals) do
        setGoals [sg]
        let quickOk ← tryTactic? (evalTactic (← `(tactic|
          first | omega | assumption | contradiction)))
        if quickOk.isSome && (← getUnsolvedGoals).isEmpty then continue
        -- Try intro + split conjunctions for `¬ P` / `P → Q` goals
        let negOk ← tryTactic? (do
          evalTactic (← `(tactic| intro _h))
          evalTactic (← `(tactic| try casesm* _ ∧ _))
          let ok1 ← tryTactic? (evalTactic (← `(tactic| first | contradiction | omega | assumption)))
          if ok1.isSome && (← getUnsolvedGoals).isEmpty then return
          let tgt ← (← getMainGoal).withContext do
            return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
          if tgt.isConstOf ``False then
            -- 1. Try contradicting any `h : ¬ P` (or `h : P → False`) in context
            let negHyps ← (← getMainGoal).withContext do
              let mut out : Array FVarId := #[]
              for decl in ← getLCtx do
                if decl.isImplementationDetail then continue
                let ty := (← instantiateMVars decl.type).cleanupAnnotations
                match ty.getAppFnArgs with
                | (``Not, _) => out := out.push decl.fvarId
                | _ =>
                  if let .forallE _ _ body _ := ty then
                    if !body.hasLooseBVar 0 && body.cleanupAnnotations.isConstOf ``False then
                      out := out.push decl.fvarId
              return out
            let mut closed := false
            for nh in negHyps do
              let saved ← Tactic.saveState
              let ok ← tryCatchRuntimeEx (do
                let curG ← getMainGoal
                let subgs ← curG.apply (mkFVar nh)
                setGoals subgs
                evalTactic (← `(tactic| all_goals repeat' apply And.intro))
                evalTactic (← `(tactic| all_goals first | omega | assumption))
                return (← getUnsolvedGoals).isEmpty)
                (fun _ => do saved.restore; return false)
              if ok then
                closed := true
                break
              else
                saved.restore
            if closed then return
            -- 2. Try instantiating any `∀ x : Int, P x` at local `Int` vars (after `split_ifs`)
            evalTactic (← `(tactic| try split_ifs at *))
            let mut still : List MVarId := []
            for bg in (← getGoals) do
              setGoals [bg]
              let okB ← tryTactic? (evalTactic (← `(tactic| first | contradiction | omega)))
              if okB.isSome && (← getUnsolvedGoals).isEmpty then continue
              let (qHyps, iVars) ← bg.withContext do
                let mut qs : Array FVarId := #[]
                let mut ivs : Array FVarId := #[]
                for decl in ← getLCtx do
                  if decl.isImplementationDetail then continue
                  let ty := (← instantiateMVars decl.type).cleanupAnnotations
                  if ty.isConstOf ``Int then
                    ivs := ivs.push decl.fvarId
                  else if let .forallE _ dom _ _ := ty then
                    if dom.cleanupAnnotations.isConstOf ``Int then
                      qs := qs.push decl.fvarId
                return (qs, ivs)
              let mut bClosed := false
              for qh in qHyps do
                if bClosed then break
                for iv in iVars do
                  let saved ← Tactic.saveState
                  let ok ← tryCatchRuntimeEx (do
                    let curG ← getMainGoal
                    let prf := mkApp (mkFVar qh) (mkFVar iv)
                    let prop ← curG.withContext do inferType prf
                    let g' ← curG.assert `_vrml_dc_inst prop prf
                    let (_, g'') ← g'.intro1
                    setGoals [g'']
                    evalTactic (← `(tactic| first | contradiction | omega))
                    return (← getUnsolvedGoals).isEmpty)
                    (fun _ => do saved.restore; return false)
                  if ok then
                    bClosed := true
                    break
                  else
                    saved.restore
              if !bClosed then still := still ++ (← getGoals)
            setGoals still
            if (← getUnsolvedGoals).isEmpty then return
          throwError "negOk did not close")
        if negOk.isSome && (← getUnsolvedGoals).isEmpty then continue
        evalTactic (← `(tactic|
          first
            | (intros; first | omega | assumption | (split_ifs at * <;> first | omega | grind) | tauto)
            | tauto
            | grind))
        subRem := subRem ++ (← getGoals)
      remaining := remaining ++ subRem
  setGoals remaining

open Lean Meta Elab Tactic in
/-- Check whether a guard expression under two `Int` binders (`bvar 1` = outer
`i`, `bvar 0` = inner `j`) contains an adjacency equality `j = i + 1` or
`i + 1 = j`. -/
private def guardIsAdjacentPair (guard : Expr) : Bool := Id.run do
  let mut stack : Array Expr := #[guard]
  let mut steps : Nat := 0
  while stack.size > 0 && steps < 256 do
    steps := steps + 1
    let e := stack.back!.cleanupAnnotations
    stack := stack.pop
    match e.getAppFnArgs with
    | (``And, #[a, b]) =>
      stack := (stack.push a).push b
    | (``Eq, #[_, lhs, rhs]) =>
      let isSuccOfOuter (t : Expr) : Bool :=
        match t.cleanupAnnotations.getAppFnArgs with
        | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
          (a.cleanupAnnotations == .bvar 1 && b.cleanupAnnotations.int? == some 1) ||
          (b.cleanupAnnotations == .bvar 1 && a.cleanupAnnotations.int? == some 1)
        | _ => false
      if (lhs.cleanupAnnotations == .bvar 0 && isSuccOfOuter rhs) ||
         (rhs.cleanupAnnotations == .bvar 0 && isSuccOfOuter lhs) then
        return true
    | _ => pure ()
  return false

open Lean Meta Elab Tactic in
/-- Case-split `p : Prop` directly in MetaM via `Classical.em` without
pretty-printing/re-elaborating syntax (avoids implicit-placeholder errors). -/
private def byCasesExpr (hName : Name) (p : Expr) : TacticM (MVarId × MVarId) := do
  let g ← getMainGoal
  let emPrf ← g.withContext do mkAppM ``Classical.em #[p]
  let emTy ← g.withContext do inferType emPrf
  let g' ← g.assert `_vrml_em emTy emPrf
  let (emFVar, g'') ← g'.intro1
  let sgs ← g''.cases emFVar #[{ varNames := [hName] }, { varNames := [hName] }]
  match sgs.toList with
  | [sg1, sg2] => return (sg1.mvarId, sg2.mvarId)
  | _ => throwError "byCasesExpr: expected 2 subgoals"

open Lean Meta Elab Tactic in
/-- O(n) syntactic exact-hypothesis and direct-contradiction closer
(`h : P ⊢ P`, or `h1 : P`, `h2 : ¬ P ⊢ G`, using `==`, zero `isDefEq`
unfolding so `Seq.index` / datatype projections can never hit `maxRecDepth`). -/
private def tryExactHyp : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let g ← getMainGoal
  let prf? ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let mut posHyps : Array (Expr × FVarId) := #[]
    let mut negHyps : Array (Expr × FVarId) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if ty == tgt then
        return some (mkFVar decl.fvarId)
      match ty.getAppFnArgs with
      | (``Not, #[inner]) => negHyps := negHyps.push (inner.cleanupAnnotations, decl.fvarId)
      | _ =>
        if ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False then
          negHyps := negHyps.push (ty.bindingDomain!.cleanupAnnotations, decl.fvarId)
        else
          posHyps := posHyps.push (ty, decl.fvarId)
    for (p, pFid) in posHyps do
      if let some (_, nFid) := negHyps.find? (·.1 == p) then
        try
          let falsePrf := mkApp (mkFVar nFid) (mkFVar pFid)
          let elim ← mkAppOptM ``False.elim #[some tgt, some falsePrf]
          return some elim
        catch _ => pure ()
    return none
  if let some prf := prf? then
    g.assign prf
    replaceMainGoal []
    return true
  return false

open Lean Meta Elab Tactic in
/-- Returns `true` iff any hypothesis or the target mentions a `Seq` transformation
(`subrange`, `dropLast`, `push`, `update`, `last`) so we skip `Seq`-simp passes
on pure `Seq.index`/`Seq.len` obligations. -/
private def hasSeqTransformOp : TacticM Bool := do
  let g ← getMainGoal
  g.withContext do
    let check (e : Expr) : Bool :=
      e.containsConst fun n =>
        n == ``Vermilion.Seq.subrange || n == ``Vermilion.Seq.dropLast ||
        n == ``Vermilion.Seq.push || n == ``Vermilion.Seq.update ||
        n == ``Vermilion.Seq.last
    if check (← instantiateMVars (← g.getType)) then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if check (← instantiateMVars decl.type) then return true
    return false

open Lean Meta Elab Tactic in
/-- Try proving `prop` via syntactic exact hyp, recursive `And` splitting
(short-circuiting on the first unprovable conjunct so 5-conjunct guards never
waste `omega` on all 5 branches!), or arrow-free `omega`. Preserves environment
changes (auxiliary `omega` lemmas) and sibling goals on success, and restores
state on failure. -/
private partial def qsTryProve (prop : Expr) : TacticM (Option Expr) := do
  let g ← getMainGoal
  let pClean := prop.cleanupAnnotations
  -- Fast O(n) syntactic exact match in context first (zero `isDefEq` unfolding)
  let exactHit? ← g.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).cleanupAnnotations == pClean then
        return some (mkFVar decl.fvarId)
    return none
  if exactHit?.isSome then return exactHit?
  -- Short-circuiting `And` split: prove left conjunct first; if false, abort in O(1)!
  match pClean.getAppFnArgs with
  | (``And, #[a, b]) =>
    let some pa ← qsTryProve a | return none
    let some pb ← qsTryProve b | return none
    return some (mkApp4 (mkConst ``And.intro) a b pa pb)
  | _ => pure ()
  let saved ← Tactic.saveState
  tryCatchRuntimeEx (do
    let origGoals ← getGoals
    let m ← g.withContext do mkFreshExprMVar pClean
    setGoals [m.mvarId!]
    let ok ← tryFastOmega
    if ok && (← getUnsolvedGoals).isEmpty then
      let prf ← instantiateMVars m
      setGoals origGoals
      return some prf
    else
      saved.restore
      return none)
    (fun _ => do saved.restore; return none)

open Lean Meta Elab Tactic in
/-- Close `Eq` goals whose two sides share the same `Seq.index s` (or unary
accessor over `Seq.index s`, or `Seq.subrange s lo`) and differ only in an
`Int` index expression provably equal by `qsTryProve` (`omega`), using
kernel-checked `congrArg`. Handles non-FVar indices like `Vermilion.chooseSpec`
that `subst_vars` cannot substitute. -/
private def tryCongrIndexEq : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let g ← getMainGoal
  let matchPair? ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    match tgt.getAppFnArgs with
    | (``Eq, #[_, lhs, rhs]) =>
      let lhs := lhs.cleanupAnnotations
      let rhs := rhs.cleanupAnnotations
      match lhs.getAppFnArgs, rhs.getAppFnArgs with
      | (``Vermilion.Seq.index, #[ty1, inst1, s1, idx1]),
        (``Vermilion.Seq.index, #[_, _, s2, idx2]) =>
        if s1.cleanupAnnotations == s2.cleanupAnnotations then
          let idxHead := lhs.getAppFn
          let fn ← withLocalDeclD `_i (mkConst ``Int) fun i => do
            mkLambdaFVars #[i] (mkApp4 idxHead ty1 inst1 s1 i)
          return some (fn, idx1.cleanupAnnotations, idx2.cleanupAnnotations)
        else return none
      | (``Vermilion.Seq.subrange, #[ty1, s1, lo1, hi1]),
        (``Vermilion.Seq.subrange, #[_, s2, lo2, hi2]) =>
        if s1.cleanupAnnotations == s2.cleanupAnnotations &&
           lo1.cleanupAnnotations == lo2.cleanupAnnotations then
          let subHead := lhs.getAppFn
          let fn ← withLocalDeclD `_hi (mkConst ``Int) fun hi => do
            mkLambdaFVars #[hi] (mkApp3 subHead ty1 s1 lo1 |>.app hi)
          return some (fn, hi1.cleanupAnnotations, hi2.cleanupAnnotations)
        else return none
      | _, _ =>
        if lhs.isApp && rhs.isApp &&
           lhs.appFn!.cleanupAnnotations == rhs.appFn!.cleanupAnnotations then
          let f := lhs.appFn!.cleanupAnnotations
          let lhsArg := lhs.appArg!.cleanupAnnotations
          match lhsArg.getAppFnArgs,
                rhs.appArg!.cleanupAnnotations.getAppFnArgs with
          | (``Vermilion.Seq.index, #[ty1, inst1, s1, idx1]),
            (``Vermilion.Seq.index, #[_, _, s2, idx2]) =>
            if s1.cleanupAnnotations == s2.cleanupAnnotations then
              let idxHead := lhsArg.getAppFn
              let fn ← withLocalDeclD `_i (mkConst ``Int) fun i => do
                mkLambdaFVars #[i] (mkApp f (mkApp4 idxHead ty1 inst1 s1 i))
              return some (fn, idx1.cleanupAnnotations, idx2.cleanupAnnotations)
            else return none
          | _, _ => return none
        else return none
    | _ => return none
  let some (fn, a, b) := matchPair? | return false
  let eqTy ← g.withContext do mkEq a b
  let some eqPrf ← qsTryProve eqTy | return false
  let prf? ← g.withContext do
    try return some (← mkCongrArg fn eqPrf)
    catch _ => return none
  let some prf := prf? | return false
  g.assign prf
  replaceMainGoal []
  return true

open Lean Meta Elab Tactic in
/-- Try closing the main goal cheaply without calling full-`isDefEq` `assumption`
(which can hit `maxRecDepth` unfolding `Seq.index`/struct projections). Handles
top-level `And` conjuncts and `congrArg` over `Seq.index` so conjunctive `∀`
bodies and `chooseSpec` index equalities close in milliseconds. -/
private def tryQuickClose : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  if ← tryExactHyp then return true
  let tgt ← (← getMainGoal).withContext do
    return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if tgt.isAppOf ``And then
    let savedAnd ← Tactic.saveState
    let okAnd ← tryCatchRuntimeEx (do
      evalTactic (← `(tactic| repeat' apply And.intro))
      let gs ← getGoals
      for sg in gs do
        setGoals [sg]
        if !(← tryExactHyp) && !(← tryCongrIndexEq) then
          let r ← tryTactic? (evalTactic (← `(tactic| first | rfl | vrml_fast_omega)))
          unless r.isSome && (← getUnsolvedGoals).isEmpty do
            throwError "and conjunct open"
      setGoals []
      return true)
      (fun _ => do savedAnd.restore; return false)
    if okAnd then return true
    savedAnd.restore
    return false
  if ← tryCongrIndexEq then return true
  let saved ← Tactic.saveState
  let ok ← tryCatchRuntimeEx (do
    let r ← tryTactic? (evalTactic (← `(tactic| first | rfl | vrml_fast_omega)))
    return r.isSome && (← getUnsolvedGoals).isEmpty)
    (fun _ => do saved.restore; return false)
  if ok then return true
  saved.restore
  return false

open Lean Meta Elab Tactic in
/-- Fire modus ponens on `(∃ x, P x) → Q` hypotheses (`choose_spec_*`) against
any matching `∃ x, P x` in context, beta-reducing `Q.headBeta` and splitting
conjunctions so `chooseSpec` bounds become immediately usable by `omega`. -/
private def fireChooseSpecMP : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  let chooseApps ← (← getMainGoal).withContext do
    let mut exHyps : Array (FVarId × Expr) := #[]
    let mut impHyps : Array (FVarId × Expr × Expr) := #[]
    let mut existingTys : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      existingTys := existingTys.push ty
      if ty.isAppOf ``Exists then
        exHyps := exHyps.push (decl.fvarId, ty)
      else if ty.isArrow then
        let dom := ty.bindingDomain!.cleanupAnnotations
        if dom.isAppOf ``Exists then
          impHyps := impHyps.push (decl.fvarId, dom, ty.bindingBody!.cleanupAnnotations)
    let mut matched : Array (FVarId × FVarId × Expr) := #[]
    for (impFid, dom, body) in impHyps do
      let betaBody := body.headBeta.cleanupAnnotations
      if existingTys.any (· == betaBody) then continue
      for (exFid, exTy) in exHyps do
        -- Pure O(n) α-equivalence (`==`): NEVER call `isDefEq`, which unfolds
        -- `Seq.subrange`/`Seq.index`/`List.drop`/`List.take` in `whnf` on mismatches!
        if dom == exTy then
          matched := matched.push (impFid, exFid, betaBody)
          break
    return matched
  if chooseApps.isEmpty then return false
  for ((impFid, exFid, body), idx) in chooseApps.zipIdx do
    let g ← getMainGoal
    let prf := mkApp (mkFVar impFid) (mkFVar exFid)
    let g' ← g.assert (Name.mkSimple s!"_vrml_choose_{idx}") body prf
    let (_, g'') ← g'.intro1
    replaceMainGoal [g'']
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  return true

open Lean Meta Elab Tactic in
/-- Syntactic O(n) modus ponens: fires `hImp : P → Q` and `hIff : A ↔ B`
(`Iff.mp` / `Iff.mpr`) whenever the premise syntactically matches an existing
hypothesis (zero `isDefEq`, zero `omega`). Unlocks `Iff` equivalences,
`spec_point_in_any` transfers, and chained `then_*_assert_*` lemmas. -/
private def fireExactHypMP : TacticM Bool := do
  let mut anyFired := false
  let mut idx : Nat := 0
  for _ in List.range 3 do
    if (← getUnsolvedGoals).isEmpty then return true
    let toFire ← (← getMainGoal).withContext do
      let mut hyps : Array (Expr × FVarId) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        hyps := hyps.push (ty, decl.fvarId)
      let mut out : Array (Expr × Expr) := #[]
      for (ty, fid) in hyps do
        if out.size ≥ 48 then break
        match ty.getAppFnArgs with
        | (``Iff, #[a, b]) =>
          let a := a.cleanupAnnotations
          let b := b.cleanupAnnotations
          if let some (_, aFid) := hyps.find? (·.1 == a) then
            unless hyps.any (·.1 == b) || out.any (·.1 == b) do
              out := out.push (b, mkApp4 (mkConst ``Iff.mp) a b (mkFVar fid) (mkFVar aFid))
          if let some (_, bFid) := hyps.find? (·.1 == b) then
            unless hyps.any (·.1 == a) || out.any (·.1 == a) do
              out := out.push (a, mkApp4 (mkConst ``Iff.mpr) a b (mkFVar fid) (mkFVar bFid))
        | _ =>
          if ty.isArrow then
            let dom := ty.bindingDomain!.cleanupAnnotations
            let body := ty.bindingBody!.cleanupAnnotations
            if body.isConstOf ``False then continue
            if dom.isConstOf ``True then
              let bodyNorm := body.headBeta.cleanupAnnotations
              unless hyps.any (·.1 == bodyNorm) || out.any (·.1 == bodyNorm) do
                out := out.push (bodyNorm, mkApp (mkFVar fid) (mkConst ``True.intro))
            else if let some (_, pFid) := hyps.find? (·.1 == dom) then
              let bodyNorm := body.headBeta.cleanupAnnotations
              unless hyps.any (·.1 == bodyNorm) || out.any (·.1 == bodyNorm) do
                out := out.push (bodyNorm, mkApp (mkFVar fid) (mkFVar pFid))
      return out
    if toFire.isEmpty then break
    anyFired := true
    for (prop, prf) in toFire do
      let g ← getMainGoal
      let g' ← g.assert (Name.mkSimple s!"_vrml_emp_{idx}") prop prf
      let (_, g'') ← g'.intro1
      replaceMainGoal [g'']
      idx := idx + 1
    evalTactic (← `(tactic| try casesm* _ ∧ _))
  return anyFired

open Lean Meta Elab Tactic in
/-- Extract the first `Seq` expression whose length or indexing appears in a
quantifier guard (e.g. `0 ≤ #0 ∧ #0 < Vermilion.Seq.len s`). Used to O(n)
pre-filter candidate indices before O(k²) 2-var instantiation. -/
private def extractGuardSeq (guard : Expr) : Option Expr := Id.run do
  let mut stack : Array Expr := #[guard.cleanupAnnotations]
  let mut steps : Nat := 0
  while stack.size > 0 && steps < 500 do
    steps := steps + 1
    let e := stack.back!.cleanupAnnotations
    stack := stack.pop
    match e.getAppFnArgs with
    | (``Vermilion.Seq.len, #[_, s]) =>
      let s := s.cleanupAnnotations
      if !s.hasLooseBVars then return some s
    | (``Vermilion.Seq.index, #[_, _, s, _]) =>
      let s := s.cleanupAnnotations
      if !s.hasLooseBVars then return some s
    | _ => pure ()
    match e with
    | .app f a => stack := (stack.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
    | .letE _ t v b _ => stack := ((stack.push t).push v).push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return none

open Lean Meta Elab Tactic in
private def qsAssertFact (name : Name) (prop proof : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let dup ← g.withContext do
    let pClean := prop.cleanupAnnotations
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).cleanupAnnotations == pClean then
        return true
    return false
  if dup then return
  let g' ← g.assert name prop proof
  let (_, g'') ← g'.intro1
  replaceMainGoal [g'']

open Lean Meta Elab Tactic in
private def qsScanCtx : TacticM
    (Array Expr × Array Expr × Array Expr × Array (FVarId × Expr) ×
     Array (FVarId × Array Expr × Expr) × Array (FVarId × Expr × Expr) ×
     Array (FVarId × Expr × Expr) × Array (FVarId × Expr × Expr)) := do
  (← getMainGoal).withContext do
    let g ← getMainGoal
    let mut intVars : Array Expr := #[]
    let mut seqIdxs : Array Expr := #[]
    let mut goalIntTerms : Array Expr := #[]
    let mut q1Unguarded : Array (FVarId × Expr) := #[]
    let mut q1Guarded : Array (FVarId × Array Expr × Expr) := #[]
    let mut q1TypeInv : Array (FVarId × Expr × Expr) := #[]
    let mut q2Adj : Array (FVarId × Expr × Expr) := #[]
    let mut q2Pair : Array (FVarId × Expr × Expr) := #[]
    let goalType ← instantiateMVars (← g.getType)
    let mut roots : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if ty.isConstOf ``Int then
        intVars := intVars.push (mkFVar decl.fvarId)
      roots := roots.push ty
      match ty with
      | .forallE bName1 bty1 body1 _ =>
        if bty1.cleanupAnnotations.isConstOf ``Int then
          match body1.cleanupAnnotations with
          | .forallE _ bty2 body2 _ =>
            if bty2.cleanupAnnotations.isConstOf ``Int then
              match body2.cleanupAnnotations with
              | .forallE _ guard body3 _ =>
                if !body3.hasLooseBVar 0 then
                  if guardIsAdjacentPair guard then
                    q2Adj := q2Adj.push (decl.fvarId, guard, body3.lowerLooseBVars 1 1)
                  else
                    q2Pair := q2Pair.push (decl.fvarId, guard, body3.lowerLooseBVars 1 1)
              | _ => pure ()
            else if !body2.hasLooseBVar 0 then
              let mut guards : Array Expr := #[bty2.cleanupAnnotations]
              let mut curBody := body2.lowerLooseBVars 1 1
              while guards.size < 3 do
                match curBody.cleanupAnnotations with
                | .forallE _ gNext bNext _ =>
                  if !bNext.hasLooseBVar 0 then
                    guards := guards.push gNext.cleanupAnnotations
                    curBody := bNext.lowerLooseBVars 1 1
                  else break
                | _ => break
              if bName1.toString.startsWith "vrml_i" && guards.size == 1 then
                q1TypeInv := q1TypeInv.push (decl.fvarId, guards[0]!, curBody)
              else
                q1Guarded := q1Guarded.push (decl.fvarId, guards, curBody)
            else
              q1Unguarded := q1Unguarded.push (decl.fvarId, body1)
          | _ =>
            q1Unguarded := q1Unguarded.push (decl.fvarId, body1)
      | _ => pure ()
    -- Push `goalType` LAST so the LIFO stack pops goal-occurring `Seq.index` terms FIRST!
    roots := roots.push goalType
    let mut stack : Array Expr := roots
    let mut steps : Nat := 0
    while stack.size > 0 && steps < 40000 do
      steps := steps + 1
      let e := stack.back!.cleanupAnnotations
      stack := stack.pop
      match e.getAppFnArgs with
      | (``Vermilion.Seq.index, #[_, _, _, idx]) =>
        let idx := idx.cleanupAnnotations
        if !idx.hasLooseBVars && seqIdxs.size < 16 then
          unless seqIdxs.any (· == idx) do seqIdxs := seqIdxs.push idx
      | (``Vermilion.chooseSpec, #[ty, _, _]) =>
        if ty.cleanupAnnotations.isConstOf ``Int && !e.hasLooseBVars && seqIdxs.size < 16 then
          unless seqIdxs.any (· == e) do seqIdxs := seqIdxs.push e
      | _ => pure ()
      match e with
      | .app f a => stack := (stack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    let mut gStack : Array Expr := #[goalType]
    let mut gSteps : Nat := 0
    while gStack.size > 0 && gSteps < 4000 && goalIntTerms.size < 4 do
      gSteps := gSteps + 1
      let e := gStack.back!.cleanupAnnotations
      gStack := gStack.pop
      if !e.hasLooseBVars then
        if let .const (.str _ s) _ := e.getAppFn then
          if s.startsWith "get_" then
            try
              if (← inferType e).cleanupAnnotations.isConstOf ``Int then
                unless goalIntTerms.any (· == e) do goalIntTerms := goalIntTerms.push e
            catch _ => pure ()
      match e with
      | .app f a => gStack := (gStack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => gStack := (gStack.push t).push b
      | .letE _ t v b _ => gStack := ((gStack.push t).push v).push b
      | .mdata _ b | .proj _ _ b => gStack := gStack.push b
      | _ => pure ()
    pure (intVars, seqIdxs, goalIntTerms, q1Unguarded, q1Guarded.reverse, q1TypeInv, q2Adj, q2Pair)

open Lean Meta Elab Tactic in
/-- O(n) pre-filter for `Seq`-indexed quantifiers: keeps occurring `seqIdxs` plus
`Int` vars provably in `[0, s.len)` before O(k²) pair instantiation. -/
private def qsFilterSeqCands (guard body : Expr)
    (baseSeqIdxs baseIntVars : Array Expr) : TacticM (Array Expr) := do
  let mut pool : Array Expr := baseSeqIdxs
  for v in baseIntVars do
    if pool.size < 14 && !pool.any (· == v) then pool := pool.push v
  let sOpt := match extractGuardSeq guard with
    | some s => some s
    | none => extractGuardSeq body
  match sOpt with
  | none => return pool.extract 0 (min pool.size 8)
  | some s =>
    let mut out : Array Expr := #[]
    for t in baseSeqIdxs do
      if out.size < 8 && !out.any (· == t) then out := out.push t
    let sLen? ← (← getMainGoal).withContext do
      try return some (← mkAppM ``Vermilion.Seq.len #[s])
      catch _ => return none
    if let some sLen := sLen? then
      let zeroE := mkIntLit 0
      for v in baseIntVars do
        if out.size ≥ 8 then break
        if out.any (· == v) then continue
        let inRngTy ← (← getMainGoal).withContext do
          let ge0 ← mkAppM ``LE.le #[zeroE, v]
          let ltL ← mkAppM ``LT.lt #[v, sLen]
          return mkAnd ge0 ltL
        if (← qsTryProve inRngTy).isSome then
          out := out.push v
    return out

open Lean Meta Elab Tactic in
/-- Collect UNDECIDED branch-split conditions: prioritizes loop-step induction
splits (`a < bound + 1` -> `a < bound`), then undecided arithmetic implication
antecedents (`a < b → ...`, `a = b → ...`), then bare `Prop` FVars appearing
both positively and negatively. Skips antecedents already decided in `LCtx`
(avoids wasting split slots on dead early-return guards!). -/
private def qsCollectSplitAnts (maxCount : Nat) (exclude : Array Expr) : TacticM (Array Expr) := do
  let (rawCands, knownPos, knownNeg) ← (← getMainGoal).withContext do
    let mut stepSplits : Array Expr := #[]
    let mut goalIteAnts : Array Expr := #[]
    let mut posArithAnts : Array Expr := #[]
    let mut negArithAnts : Array Expr := #[]
    let mut posPropFVars : Array Expr := #[]
    let mut negPropFVars : Array Expr := #[]
    let mut knownPos : Array Expr := #[]
    let mut knownNeg : Array Expr := #[]
    -- Collect undecided arithmetic `ite`/`dite` guards directly from the target
    -- (e.g. `if s.len = 0 then 0 else ...` after unfolding recursive specs).
    let tgt ← instantiateMVars (← getMainTarget)
    let mut tStack : Array Expr := #[tgt]
    let mut tSteps : Nat := 0
    while tStack.size > 0 && tSteps < 2000 && goalIteAnts.size < 2 do
      tSteps := tSteps + 1
      let e := tStack.back!.cleanupAnnotations
      tStack := tStack.pop
      if !e.hasLooseBVars then
        match e.getAppFnArgs with
        | (``ite, #[_, p, _, _, _]) | (``dite, #[_, p, _, _, _]) =>
          let p := p.cleanupAnnotations
          if !p.hasLooseBVars && !exclude.any (· == p) && !goalIteAnts.any (· == p) then
            goalIteAnts := goalIteAnts.push p
        | _ => pure ()
      match e with
      | .app f a => tStack := (tStack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => tStack := (tStack.push t).push b
      | .letE _ t v b _ => tStack := ((tStack.push t).push v).push b
      | .mdata _ b | .proj _ _ b => tStack := tStack.push b
      | _ => pure ()
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``Not, #[inner]) =>
        let inner := inner.cleanupAnnotations
        unless knownNeg.any (· == inner) do knownNeg := knownNeg.push inner
      | _ =>
        if ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False then
          let inner := ty.bindingDomain!.cleanupAnnotations
          unless knownNeg.any (· == inner) do knownNeg := knownNeg.push inner
        else if !ty.isForall then
          unless knownPos.any (· == ty) do knownPos := knownPos.push ty
      -- Loop-step induction split `lhs < bound + 1` -> `lhs < bound`
      match ty.getAppFnArgs with
      | (``LT.lt, #[t, _, lhs, rhs]) =>
        if t.cleanupAnnotations.isConstOf ``Int then
          let lhs := lhs.cleanupAnnotations
          match rhs.cleanupAnnotations.getAppFnArgs with
          | (``HAdd.hAdd, #[_, _, _, _, bound, one]) =>
            if lhs.isFVar && one.cleanupAnnotations.int? == some 1 then
              let bound := bound.cleanupAnnotations
              if !bound.hasLooseBVars then
                let ltPred ← mkAppM ``LT.lt #[lhs, bound]
                unless stepSplits.any (· == ltPred) || exclude.any (· == ltPred) do
                  stepSplits := stepSplits.push ltPred
          | _ => pure ()
      | _ => pure ()
      if !ty.isArrow then continue
      let ant := ty.bindingDomain!.cleanupAnnotations
      let body := ty.bindingBody!.cleanupAnnotations
      if body.isConstOf ``False then continue
      let isNegAnt := ant.isAppOf ``Not
      let normAnt := match ant.getAppFnArgs with
        | (``Not, #[inner]) => inner.cleanupAnnotations
        | _ => ant
      match normAnt.getAppFnArgs with
      | (``LT.lt, _) | (``LE.le, _) | (``GT.gt, _) | (``GE.ge, _) | (``Eq, _) =>
        unless exclude.any (· == normAnt) do
          if isNegAnt then
            unless negArithAnts.any (· == normAnt) do negArithAnts := negArithAnts.push normAnt
          else
            unless posArithAnts.any (· == normAnt) do posArithAnts := posArithAnts.push normAnt
      | _ =>
        if let .fvar fid := normAnt then
          let d ← fid.getDecl
          if (← instantiateMVars d.type).cleanupAnnotations.isProp then
            if isNegAnt then
              unless negPropFVars.any (· == normAnt) do negPropFVars := negPropFVars.push normAnt
            else
              unless posPropFVars.any (· == normAnt) do posPropFVars := posPropFVars.push normAnt
    -- Complementary `if/else` forks (`P → ...` AND `¬ P → ...`) beat one-sided guards (`i > 0 → ...`)
    let mut compArithAnts : Array Expr := #[]
    let mut oneSidedArithAnts : Array Expr := #[]
    for a in posArithAnts do
      if negArithAnts.any (· == a) then
        unless compArithAnts.any (· == a) do compArithAnts := compArithAnts.push a
      else
        unless oneSidedArithAnts.any (· == a) do oneSidedArithAnts := oneSidedArithAnts.push a
    for a in negArithAnts do
      unless compArithAnts.any (· == a) || oneSidedArithAnts.any (· == a) do
        oneSidedArithAnts := oneSidedArithAnts.push a
    let mut propAnts : Array Expr := #[]
    for p in posPropFVars do
      if negPropFVars.any (· == p) && !exclude.any (· == p) && !propAnts.any (· == p) then
        propAnts := propAnts.push p
    -- Priority order: loop-step splits, goal `ite`/`dite` guards, complementary
    -- if/else arithmetic forks, complementary bare Prop flags, then one-sided guards
    return (stepSplits ++ goalIteAnts ++ compArithAnts ++ propAnts ++ oneSidedArithAnts, knownPos, knownNeg)
  let mut out : Array Expr := #[]
  for cand in rawCands do
    if out.size ≥ maxCount then break
    if out.any (· == cand) then continue
    if knownPos.any (· == cand) || knownNeg.any (· == cand) then continue
    -- Fast check: skip if `omega` already decides `cand` or `¬ cand`
    let decided ← do
      if cand.isFVar then
        pure false
      else
        if (← qsTryProve cand).isSome then
          pure true
        else
          let negCand := mkApp (mkConst ``Not) cand
          pure (← qsTryProve negCand).isSome
    if !decided then
      out := out.push cand
  return out

open Lean Meta Elab Tactic in
/-- Fire arithmetic/Prop modus ponens `P → Q` (2 rounds, memoizing `P` proofs so
duplicate branch guards like 8 copies of `segs[i].memsz > 0 → ...` pay `omega` ONCE). -/
private def qsBranchMP (tag : String) : TacticM Bool := do
  let mut mpIdx : Nat := 0
  let mut anyFired := false
  for _ in List.range 2 do
    if (← getUnsolvedGoals).isEmpty then return true
    let mpHyps ← (← getMainGoal).withContext do
      let mut out : Array (FVarId × Expr × Expr) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if ty.isArrow then
          let dom := ty.bindingDomain!.cleanupAnnotations
          let body := ty.bindingBody!.cleanupAnnotations
          if !body.isConstOf ``False then
            let tryIt := match dom.getAppFnArgs with
              | (``LT.lt, _) | (``LE.le, _) | (``GT.gt, _) | (``GE.ge, _) | (``Eq, _) => true
              | (``Not, #[inner]) =>
                match inner.cleanupAnnotations with
                | .fvar _ => true
                | _ =>
                  match inner.cleanupAnnotations.getAppFnArgs with
                  | (``LT.lt, _) | (``LE.le, _) | (``GT.gt, _) | (``GE.ge, _) | (``Eq, _) => true
                  | _ => false
              | _ => dom.isFVar
            if tryIt && out.size < 64 then
              out := out.push (decl.fvarId, dom, body)
      return out
    let mut fired := false
    let mut domCache : Array (Expr × Option Expr) := #[]
    for (mpFid, dom, body) in mpHyps do
      let dPrf? ← match domCache.find? (·.1 == dom) with
        | some (_, cached) => pure cached
        | none =>
          let res ← qsTryProve dom
          domCache := domCache.push (dom, res)
          pure res
      if let some dPrf := dPrf? then
        qsAssertFact (Name.mkSimple s!"{tag}_{mpIdx}") body (mkApp (mkFVar mpFid) dPrf)
        mpIdx := mpIdx + 1
        fired := true
        anyFired := true
    if fired then
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      let _ ← normalizeImpFalse
      let _ ← propagateBarePropHyps
      collapseInRangeEmods (allowOmega := true) (doReduceMod := true)
      let _ ← fireExactHypMP
      let _ ← fireChooseSpecMP
      if ← tryQuickClose then return true
    else
      break
  return anyFired

open Lean Meta Elab Tactic in
/-- Substitute `v = rhs` when `omega` proves a `Seq.index` `Int` FVar equals
another `Seq.index` term (e.g. `b = i`, `a = j`, `i = prev_write + 1`).
Restricted to `brSeqIdxs` to avoid testing irrelevant value/flag variables. -/
private def qsBranchSubstEq : TacticM Bool := do
  let (_, brSeqIdxs, _, _, _, _, _, _) ← qsScanCtx
  let mut didSubstEq := false
  let mut eqTries : Nat := 0
  -- Prefer FVar-to-FVar equalities first (e.g. `i_2 = prev_write`), and never
  -- attempt `v1 = v2` when `v2` contains `v1` (cannot `subst` self-referential eqs!).
  for passFVarOnly in #[true, false] do
    for idx1 in List.range brSeqIdxs.size do
      if (← getUnsolvedGoals).isEmpty || eqTries ≥ 12 then break
      let v1 := brSeqIdxs[idx1]!
      let .fvar f1 := v1 | continue
      let okV1 ← (← getMainGoal).withContext do return (← getLCtx).contains f1
      if !okV1 then continue
      for idx2 in List.range brSeqIdxs.size do
        if (← getUnsolvedGoals).isEmpty || eqTries ≥ 12 then break
        if idx2 == idx1 then continue
        let v2 := brSeqIdxs[idx2]!
        if passFVarOnly != v2.isFVar then continue
        if v2.isFVar && idx2 < idx1 then continue
        if !v2.isFVar && v2.containsFVar f1 then continue
        let curG ← getMainGoal
        let okNow ← curG.withContext do return (← getLCtx).contains f1
        if !okNow then break
        if let .fvar f2 := v2 then
          let ok2 ← curG.withContext do return (← getLCtx).contains f2
          if !ok2 then continue
        eqTries := eqTries + 1
        let eqTy ← curG.withContext do mkEq v1 v2
        if let some eqPrf ← qsTryProve eqTy then
          let curG ← getMainGoal
          let g' ← curG.assert `_vrml_qs_eq eqTy eqPrf
          let (_, g'') ← g'.intro1
          setGoals [g'']
          evalTactic (← `(tactic| try subst_vars))
          evalTactic (← `(tactic|
            try simp only [
              Int.sub_add_cancel, Int.add_sub_cancel,
              Int.add_zero, Int.zero_add, Int.sub_zero,
              Vermilion.add_one_add_one] at *))
          didSubstEq := true
          if ← tryQuickClose then return true
  return didSubstEq

open Lean Meta Elab Tactic in
/-- Rewrite proven `Vermilion.chooseSpec (...) = rhs` equalities (where `rhs` is
a simpler non-`chooseSpec` index term like `write_idx`, `prev_write + 1`, or
`read_idx`) across the target and non-`∀` hypotheses. Essential when `choose`
lands on the boundary element of an updated/extended slice (`¬ (j < write_idx)`
with `j < write_idx + 1` -> `j = write_idx`). -/
private def qsRewriteChooseSpecEqs : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let (intVars, seqIdxs, _, _, _, _, _, _) ← qsScanCtx
  let csTerms := seqIdxs.filter fun e => e.isAppOf ``Vermilion.chooseSpec
  if csTerms.isEmpty then return false
  let mut nonCsTerms := seqIdxs.filter fun e => !(e.containsConst (· == ``Vermilion.chooseSpec))
  for v in intVars do
    if nonCsTerms.size < 12 && !nonCsTerms.any (· == v) then
      nonCsTerms := nonCsTerms.push v
  if nonCsTerms.isEmpty then return false
  let mut didAny := false
  let mut tries : Nat := 0
  for cs in csTerms do
    if (← getUnsolvedGoals).isEmpty || tries ≥ 12 then break
    for rhs in nonCsTerms do
      if (← getUnsolvedGoals).isEmpty || tries ≥ 12 then break
      tries := tries + 1
      let gNow ← getMainGoal
      let eqTy ← gNow.withContext do mkEq cs rhs
      if let some eqPrf ← qsTryProve eqTy then
        let g' ← gNow.assert `_vrml_cs_eq eqTy eqPrf
        let (eqFid, g'') ← g'.intro1
        let hypsToSimp ← g''.withContext do
          let mut out : Array FVarId := #[]
          for decl in ← getLCtx do
            if decl.isImplementationDetail || decl.fvarId == eqFid then continue
            let ty := (← instantiateMVars decl.type).cleanupAnnotations
            let isForall := ty.isForall && !(ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False)
            if !isForall && ty.containsConst (· == ``Vermilion.chooseSpec) then
              out := out.push decl.fvarId
          return out
        let ctx ← g''.withContext do
          let mut st : SimpTheorems := {}
          st ← st.add (.fvar eqFid) #[] (mkFVar eqFid)
          Simp.mkContext { failIfUnchanged := false } #[st]
        match (← simpGoal g'' ctx (simplifyTarget := true) (fvarIdsToSimp := hypsToSimp)).1 with
        | none => setGoals []; return true
        | some (_, g3) => setGoals [g3]
        didAny := true
        break
  return didAny

open Lean Meta Elab Tactic in
/-- Q1-guard boundary split (`v < bound`) and pairwise trichotomy (`v < p` / `v = p` / `p < v`)
for binary-search and pairwise-sorted universal goals. -/
private def qsBranchBoundaryAndTrichotomy
    (brSeqIdxs2 : Array Expr)
    (brQ1G2 : Array (FVarId × Array Expr × Expr))
    (brQ2Pair2 : Array (FVarId × Expr × Expr)) : TacticM Bool := do
  if !brQ1G2.isEmpty then
    let mut q1Bounds : Array Expr := #[]
    for (_, guards, _) in brQ1G2 do
      for gd in guards do
        let mut st : Array Expr := #[gd.cleanupAnnotations]
        while st.size > 0 && q1Bounds.size < 4 do
          let cur := st.back!.cleanupAnnotations
          st := st.pop
          match cur.getAppFnArgs with
          | (``And, #[a, b]) => st := (st.push a).push b
          | (``LT.lt, #[_, _, lhs, rhs]) =>
            let lhs := lhs.cleanupAnnotations
            let rhs := rhs.cleanupAnnotations
            if lhs == mkBVar 0 && rhs.isFVar && !q1Bounds.any (· == rhs) then
              q1Bounds := q1Bounds.push rhs
          | _ => pure ()
    let mut bndTries : Nat := 0
    for bnd in q1Bounds do
      if bndTries ≥ 3 then break
      for v in brSeqIdxs2 do
        if bndTries ≥ 3 then break
        if !v.isFVar || v == bnd then continue
        let ltTy ← (← getMainGoal).withContext do mkAppM ``LT.lt #[v, bnd]
        let geTy ← (← getMainGoal).withContext do mkAppM ``LE.le #[bnd, v]
        if (← qsTryProve ltTy).isSome || (← qsTryProve geTy).isSome then continue
        bndTries := bndTries + 1
        let savedBnd ← Tactic.saveState
        let okBnd ← tryCatchRuntimeEx (do
          let (gLt, gGe) ← byCasesExpr `_vrml_q1bnd ltTy
          for bg in [gLt, gGe] do
            setGoals [bg]
            for (fid, guards, body) in brQ1G2 do
              let mut gPrfs : Array Expr := #[]
              let mut allOk := true
              for gd in guards do
                if let some gPrf ← qsTryProve (gd.instantiate1 v) then
                  gPrfs := gPrfs.push gPrf
                else
                  allOk := false
                  break
              if allOk then
                qsAssertFact `_vrml_q1bnd_inst (body.instantiate1 v) (mkAppN (mkApp (mkFVar fid) v) gPrfs)
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            if !(← tryQuickClose) then throwError "q1bnd open"
          return (← getUnsolvedGoals).isEmpty)
          (fun _ => do savedBnd.restore; return false)
        if okBnd then return true
  if !brQ2Pair2.isEmpty then
    let mut triTries : Nat := 0
    let mut vTried : Nat := 0
    for v in brSeqIdxs2 do
      if triTries ≥ 4 || vTried ≥ 2 then break
      if !v.isFVar then continue
      vTried := vTried + 1
      for p in brSeqIdxs2 do
        if triTries ≥ 4 then break
        if v == p then continue
        let ltTy ← (← getMainGoal).withContext do mkAppM ``LT.lt #[v, p]
        let gtTy ← (← getMainGoal).withContext do mkAppM ``LT.lt #[p, v]
        let eqTy0 ← (← getMainGoal).withContext do mkEq v p
        if (← qsTryProve ltTy).isSome || (← qsTryProve gtTy).isSome || (← qsTryProve eqTy0).isSome then
          continue
        triTries := triTries + 1
        let savedTri ← Tactic.saveState
        let okTri ← tryCatchRuntimeEx (do
          let (gLt, gGe) ← byCasesExpr `_vrml_tri_lt ltTy
          setGoals [gLt]
          for (fid, guard, body) in brQ2Pair2 do
            let guardT := guard.instantiateRev #[v, p]
            if let some gPrf ← qsTryProve guardT then
              qsAssertFact `_vrml_tri_q1 (body.instantiateRev #[v, p]) (mkApp3 (mkFVar fid) v p gPrf)
          evalTactic (← `(tactic| try casesm* _ ∧ _))
          if !(← tryQuickClose) then throwError "tri lt open"
          setGoals [gGe]
          let (gGt, gEq) ← byCasesExpr `_vrml_tri_gt gtTy
          setGoals [gGt]
          for (fid, guard, body) in brQ2Pair2 do
            let guardT := guard.instantiateRev #[p, v]
            if let some gPrf ← qsTryProve guardT then
              qsAssertFact `_vrml_tri_q2 (body.instantiateRev #[p, v]) (mkApp3 (mkFVar fid) p v gPrf)
          evalTactic (← `(tactic| try casesm* _ ∧ _))
          if !(← tryQuickClose) then throwError "tri gt open"
          setGoals [gEq]
          let eqTy ← gEq.withContext do mkEq v p
          if let some eqPrf ← qsTryProve eqTy then
            let g' ← gEq.assert `_vrml_tri_eq eqTy eqPrf
            let (_, g'') ← g'.intro1
            setGoals [g'']
            evalTactic (← `(tactic| try subst_vars))
          if !(← tryQuickClose) then throwError "tri eq open"
          return (← getUnsolvedGoals).isEmpty)
          (fun _ => do savedTri.restore; return false)
        if okTri then return true
  return false

open Lean Meta Elab Tactic in
/-- Rewrite cycle-free `Seq.last`, `Seq.dropLast`, and cross-sequence `Seq.index`
equalities (`new_ranges.index k = prev_ranges.index k`, `s.last = ...`, etc.)
into the target so properties transfer across sequence copies/updates. -/
private def qsRewriteSeqEqs : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let gNow ← getMainGoal
  let (seqEqs, hypsToSimp) ← gNow.withContext do
    let mut eqs : Array FVarId := #[]
    let mut lhsKeys : Array Expr := #[]
    let mut rhsSeqs : Array Expr := #[]
    let mut allHyps : Array (FVarId × Bool) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      let isForall := ty.isForall && !(ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False)
      allHyps := allHyps.push (decl.fvarId, !isForall)
      match ty.getAppFnArgs with
      | (``Eq, #[_, lhs, rhs]) =>
        let lhs := lhs.cleanupAnnotations
        let rhs := rhs.cleanupAnnotations
        if lhs == rhs then continue
        match lhs.getAppFnArgs with
        | (``Vermilion.Seq.last, _) | (``Vermilion.Seq.dropLast, _) =>
          unless lhsKeys.any (· == lhs) do
            lhsKeys := lhsKeys.push lhs
            eqs := eqs.push decl.fvarId
        | (``Vermilion.Seq.index, #[_, _, sLhs, idxLhs]) =>
          let sLhs := sLhs.cleanupAnnotations
          let idxLhs := idxLhs.cleanupAnnotations
          -- Rewrite cross-sequence `s1.index i = s2.index j` (or concrete ctor)
          -- where `sLhs` does not appear on any RHS, OR strictly-decreasing
          -- same-sequence `s.index (chooseSpec ..) = s.index r` where `r` has
          -- no `chooseSpec` (strictly terminating, zero cycles!).
          let rhsInfo? : Option (Expr × Expr) := match rhs.getAppFnArgs with
            | (``Vermilion.Seq.index, #[_, _, sRhs, idxRhs]) =>
              some (sRhs.cleanupAnnotations, idxRhs.cleanupAnnotations)
            | _ => none
          let allowSameSeq := match rhsInfo? with
            | some (sRhs, idxRhs) =>
              sRhs == sLhs &&
                idxLhs.containsConst (· == ``Vermilion.chooseSpec) &&
                !(idxRhs.containsConst (· == ``Vermilion.chooseSpec))
            | none => false
          let cyclic := match rhsInfo? with
            | some (sRhs, _) =>
              if allowSameSeq then false
              else sRhs == sLhs || rhsSeqs.any (· == sLhs)
            | none => false
          if !cyclic && !lhsKeys.any (· == lhs) then
            lhsKeys := lhsKeys.push lhs
            if !allowSameSeq then
              if let some (sRhs, _) := rhsInfo? then
                unless rhsSeqs.any (· == sRhs) do rhsSeqs := rhsSeqs.push sRhs
            eqs := eqs.push decl.fvarId
        | _ => pure ()
      | _ => pure ()
    let mut simps : Array FVarId := #[]
    for (fid, simpable) in allHyps do
      if simpable && !eqs.contains fid then
        simps := simps.push fid
    return (eqs, simps)
  if !seqEqs.isEmpty then
    let ctx ← gNow.withContext do
      let mut st : SimpTheorems := {}
      for fid in seqEqs do
        st ← st.add (.fvar fid) #[] (mkFVar fid)
      Simp.mkContext { failIfUnchanged := false } #[st]
    match (← simpGoal gNow ctx (simplifyTarget := true) (fvarIdsToSimp := hypsToSimp)).1 with
    | none => replaceMainGoal []
    | some (_, g') => replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- Pure MetaM existential witness search (`Exists.intro t ?body`, ZERO `delab`
so complex `Vermilion.chooseSpec` witnesses work without pretty-printing failures).
Also reduces a goal `G` via `hIff : (∃ _, _) ↔ G` (`Iff.mp`) when present. -/
private def qsTryExistsWitnessDirect (cands : Array Expr) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let curGoalTy ← (← getMainGoal).withContext do
    return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  match curGoalTy.getAppFnArgs with
  | (``Exists, #[α, pred]) =>
    -- Try `chooseSpec` witnesses first (typical in `point_in_any` / existential transfer VCs)
    let csCands := cands.filter fun e => e.isAppOf ``Vermilion.chooseSpec
    let otherCands := cands.filter fun e => !(e.isAppOf ``Vermilion.chooseSpec)
    let orderedCands := csCands ++ otherCands
    for t in orderedCands do
      let saved ← Tactic.saveState
      let ok ← tryCatchRuntimeEx (do
        let g ← getMainGoal
        let tTy ← g.withContext do inferType t
        unless tTy.cleanupAnnotations == α.cleanupAnnotations do
          throwError "witness type mismatch"
        let bodyTy := pred.beta #[t]
        let mBody ← g.withContext do mkFreshExprMVar bodyTy
        let exPrf ← g.withContext do mkAppOptM ``Exists.intro #[some α, some pred, some t, some mBody]
        g.assign exPrf
        setGoals [mBody.mvarId!]
        -- Fast path: if the witness's bounds + property already hold verbatim
        -- (e.g. `assert_14` / `assert_16` after splitting an `if/else` proof block),
        -- close in <1ms without invoking `qsSimpSeq`!
        if ← tryQuickClose then return true
        let bodyHasSeq := bodyTy.containsConst fun n =>
          n == ``Vermilion.Seq.subrange || n == ``Vermilion.Seq.dropLast ||
          n == ``Vermilion.Seq.push || n == ``Vermilion.Seq.update ||
          n == ``Vermilion.Seq.last
        if bodyHasSeq then
          qsSimpSeq (targetOnly := true) (fullSeq := true)
        qsRewriteSeqEqs
        if ← tryQuickClose then return true
        return false)
        (fun _ => do saved.restore; return false)
      if ok then return true
      saved.restore
    return false
  | _ => return false

open Lean Meta Elab Tactic in
/-- Pure MetaM existential witness search (`Exists.intro t ?body`, ZERO `delab`
so complex `Vermilion.chooseSpec` witnesses work without pretty-printing failures).
Also reduces a goal `G` via any `hIff : A ↔ G` / `G ↔ A` (including `(∃ _, _) ↔ (∃ _, _)`)
when direct witnessing does not close `G`. -/
private def qsTryExistsWitness (cands : Array Expr) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  if ← qsTryExistsWitnessDirect cands then return true
  let goalTy ← (← getMainGoal).withContext do
    return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let iffReds ← (← getMainGoal).withContext do
    let mut out : Array (Expr × Expr) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``Iff, #[a, b]) =>
        let a := a.cleanupAnnotations
        let b := b.cleanupAnnotations
        if b == goalTy && a != goalTy && a.isAppOf ``Exists then
          out := out.push (a, mkApp3 (mkConst ``Iff.mp) a b (mkFVar decl.fvarId))
        if a == goalTy && b != goalTy && b.isAppOf ``Exists then
          out := out.push (b, mkApp3 (mkConst ``Iff.mpr) a b (mkFVar decl.fvarId))
      | _ => pure ()
    return out
  for (exTy, impFn) in iffReds do
    let saved ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (do
      let g ← getMainGoal
      let mEx ← g.withContext do mkFreshExprMVar exTy
      g.assign (mkApp impFn mEx)
      setGoals [mEx.mvarId!]
      if ← tryExactHyp then return true
      if ← qsTryExistsWitnessDirect cands then return true
      return false)
      (fun _ => do saved.restore; return false)
    if ok then return true
    saved.restore
  return false

open Lean Meta Elab Tactic in
/-- Finish a single branch after case splitting: simplify `Seq`/struct accessors,
fire modus ponens, substitute proven index equalities, re-instantiate quantifiers,
and run boundary/trichotomy splits. -/
private def qsFinishBranch (light : Bool := false) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  let iteChanged ← reduceIteAccessors
  if (← getUnsolvedGoals).isEmpty then return
  let _ ← normalizeImpFalse
  let _ ← propagateBarePropHyps
  if (← getUnsolvedGoals).isEmpty then return
  let gBeforeSubst ← getMainGoal
  evalTactic (← `(tactic| try subst_vars))
  if (← getUnsolvedGoals).isEmpty then return
  let gAfterSubst ← getMainGoal
  let substChanged := gAfterSubst != gBeforeSubst
  collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
  if (← getUnsolvedGoals).isEmpty then return
  let doSeqSimp ← hasSeqTransformOp
  let gNow ← getMainGoal
  let accNames ← if iteChanged || substChanged || doSeqSimp then
    let ctorTypes ← collectConstructedTypeNames gNow
    collectDatatypeAccessorNames gNow (some ctorTypes)
  else
    pure #[]
  if !accNames.isEmpty && doSeqSimp then
    qsSimpSeq (extraLemmas := accNames)
  else if !accNames.isEmpty then
    let accTerms ← accNames.mapM fun n =>
      `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
    let accSep : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," :=
      Syntax.TSepArray.ofElems (accTerms.map fun s => ⟨s.raw⟩)
    evalTactic (← `(tactic|
      try simp only [
        $accSep,*, if_pos, if_neg, dif_pos, dif_neg,
        false_implies, true_implies, and_true, true_and,
        and_false, false_and, not_false_eq_true, not_true_eq_false, not_not] at *))
  else if doSeqSimp then
    qsSimpSeq
  if (← getUnsolvedGoals).isEmpty then return
  if ← tryQuickClose then return
  let mpFired ← qsBranchMP "_vrml_mp"
  if (← getUnsolvedGoals).isEmpty then return
  if mpFired then
    evalTactic (← `(tactic| try subst_vars))
    if (← getUnsolvedGoals).isEmpty then return
    let doSeqPost ← hasSeqTransformOp
    let gPost ← getMainGoal
    let accPost ← do
      let ct ← collectConstructedTypeNames gPost
      collectDatatypeAccessorNames gPost (some ct)
    if !accPost.isEmpty && doSeqPost then
      qsSimpSeq (extraLemmas := accPost)
    else if !accPost.isEmpty then
      let accTerms ← accPost.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      let accSep : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," :=
        Syntax.TSepArray.ofElems (accTerms.map fun s => ⟨s.raw⟩)
      evalTactic (← `(tactic| try simp only [$accSep,*, if_pos, if_neg, dif_pos, dif_neg] at *))
    else if doSeqPost then
      qsSimpSeq
    if (← getUnsolvedGoals).isEmpty then return
  let exactFired ← fireExactHypMP
  if mpFired || exactFired then
    let _ ← normalizeImpFalse
    evalTactic (← `(tactic| try casesm* _ ∧ _))
    collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
    -- Rewrite any local no-overflow clip equality `h : (e % M) = e` / `Vermilion.emod e M = e`
    -- (strictly size-decreasing, e.g. loop invariants carrying `pa_end % 2^64 = pa_end`).
    if !(← getUnsolvedGoals).isEmpty then
      let gM ← getMainGoal
      let modEqFids ← gM.withContext do
        let mut out : Array FVarId := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          match ty.getAppFnArgs with
          | (``Eq, #[_, lhs, rhs]) =>
            let isModSelf := match lhs.cleanupAnnotations.getAppFnArgs with
              | (``HMod.hMod, #[_, _, _, _, a, _]) => a.cleanupAnnotations == rhs.cleanupAnnotations
              | (``Vermilion.emod, #[a, _]) => a.cleanupAnnotations == rhs.cleanupAnnotations
              | _ => false
            if isModSelf then out := out.push decl.fvarId
          | _ => pure ()
        return out
      if !modEqFids.isEmpty then
        let (ctxM, toSimpM) ← gM.withContext do
          let mut st : SimpTheorems := {}
          for fid in modEqFids do
            st ← st.add (.fvar fid) #[] (mkFVar fid)
          let mut fids : Array FVarId := #[]
          for decl in ← getLCtx do
            unless decl.isImplementationDetail || modEqFids.contains decl.fvarId do
              fids := fids.push decl.fvarId
          return (← Simp.mkContext { failIfUnchanged := false } #[st], fids)
        match (← simpGoal gM ctxM (simplifyTarget := true) (fvarIdsToSimp := toSimpM)).1 with
        | none => replaceMainGoal []; return
        | some (_, gM') => replaceMainGoal [gM']
    let _ ← fireChooseSpecMP
    let _ ← qsRewriteChooseSpecEqs
    qsRewriteSeqEqs
    if ← tryQuickClose then return
  let (brIntVars2, brSeqIdxs2, _, _, brQ1G2, brQ1TypeInv2, brQ2Adj2, brQ2Pair2) ← qsScanCtx
  let mut brCands : Array Expr := brSeqIdxs2
  for v in brIntVars2 do
    if brCands.size < 12 && !brCands.any (· == v) then brCands := brCands.push v
  let mut brBudget : Nat := 16
  let mut brFactIdx : Nat := 0
  for (fid, guards, body) in brQ1G2 do
    if brBudget == 0 || (← getUnsolvedGoals).isEmpty then break
    let q1Pool ← if guards.size == 1 && !brSeqIdxs2.isEmpty && (extractGuardSeq guards[0]!).isSome then
      pure brSeqIdxs2
    else
      pure brCands
    let mut qTries : Nat := 0
    let mut addedThisQ := false
    for v in q1Pool do
      if brBudget == 0 || qTries ≥ 6 || (← getUnsolvedGoals).isEmpty then break
      qTries := qTries + 1
      let mut gPrfs : Array Expr := #[]
      let mut allOk := true
      for gd in guards do
        let guardT := gd.instantiate1 v
        if let some gPrf ← qsTryProve guardT then
          gPrfs := gPrfs.push gPrf
        else
          allOk := false
          break
      if allOk then
        let prop := body.instantiate1 v
        let prf := mkAppN (mkApp (mkFVar fid) v) gPrfs
        qsAssertFact (Name.mkSimple s!"_vrml_q1b_{brFactIdx}") prop prf
        brFactIdx := brFactIdx + 1
        brBudget := brBudget - 1
        addedThisQ := true
        -- Early exit right after instantiating the primary goal index!
        if qTries ≤ 2 then
          evalTactic (← `(tactic| try casesm* _ ∧ _))
          if ← tryQuickClose then return
    if addedThisQ then
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if doSeqSimp then
        qsSimpSeq
      let _ ← fireExactHypMP
      qsRewriteSeqEqs
      if ← tryQuickClose then return
  -- Try `brQ2Pair2` & `brQ2Adj2` BEFORE `qsBranchSubstEq` / `brQ1TypeInv2`!
  -- Dedicated `brQ2Budget` + per-quantifier try cap so `brQ1G2` and earlier
  -- 2-var quantifiers (`orig` sortedness) can NEVER starve later 2-var
  -- quantifiers (`prev_ranges` separation / `page_disjoint`).
  let mut brQ2Budget : Nat := 16
  for (fid, guard, body) in brQ2Pair2 do
    if brQ2Budget == 0 || (← getUnsolvedGoals).isEmpty then break
    let pCandsAll ← qsFilterSeqCands guard body brSeqIdxs2 brIntVars2
    let pCands := pCandsAll.extract 0 (min pCandsAll.size 4)
    let mut q2Tries : Nat := 0
    let mut addedThisQ := false
    for t1 in pCands do
      for t2 in pCands do
        if brQ2Budget == 0 || q2Tries ≥ 8 || (← getUnsolvedGoals).isEmpty then break
        if t1 == t2 then continue
        q2Tries := q2Tries + 1
        let guardT := guard.instantiateRev #[t1, t2]
        if let some gPrf ← qsTryProve guardT then
          let prop := body.instantiateRev #[t1, t2]
          let prf := mkApp3 (mkFVar fid) t1 t2 gPrf
          qsAssertFact (Name.mkSimple s!"_vrml_q2pb_{brFactIdx}") prop prf
          brFactIdx := brFactIdx + 1
          brQ2Budget := brQ2Budget - 1
          addedThisQ := true
          if q2Tries ≤ 4 then
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            if ← tryQuickClose then return
    if addedThisQ then
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if ← tryQuickClose then return
  let oneExpr : Expr := mkIntLit 1
  for (fid, guard, body) in brQ2Adj2 do
    if brQ2Budget == 0 || (← getUnsolvedGoals).isEmpty then break
    let aCands ← qsFilterSeqCands guard body brSeqIdxs2 brIntVars2
    let mut q2aTries : Nat := 0
    for t in aCands do
      if brQ2Budget == 0 || q2aTries ≥ 8 then break
      let tPlus1 ← (← getMainGoal).withContext do mkAppM ``HAdd.hAdd #[t, oneExpr]
      let tMinus1 ← (← getMainGoal).withContext do mkAppM ``HSub.hSub #[t, oneExpr]
      for (a, b) in #[(t, tPlus1), (tMinus1, t)] do
        if brQ2Budget == 0 || q2aTries ≥ 8 then break
        q2aTries := q2aTries + 1
        let guardT := guard.instantiateRev #[a, b]
        if let some gPrf ← qsTryProve guardT then
          let prop := body.instantiateRev #[a, b]
          let prf := mkApp3 (mkFVar fid) a b gPrf
          qsAssertFact (Name.mkSimple s!"_vrml_q2ab_{brFactIdx}") prop prf
          brFactIdx := brFactIdx + 1
          brQ2Budget := brQ2Budget - 1
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  if doSeqSimp && brFactIdx > 0 then
    qsSimpSeq
  collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
  qsRewriteSeqEqs
  if ← tryQuickClose then return
  if ← qsTryExistsWitness brCands then return
  if ← qsBranchBoundaryAndTrichotomy brSeqIdxs2 brQ1G2 brQ2Pair2 then return
  if light then return
  -- Only pay for `qsBranchSubstEq` + `brQ1TypeInv2` if direct instantiation didn't close!
  let didSubstEq ← qsBranchSubstEq
  if (← getUnsolvedGoals).isEmpty then return
  if didSubstEq then
    let _ ← qsBranchMP "_vrml_mp2"
    if (← getUnsolvedGoals).isEmpty then return
    qsRewriteSeqEqs
    if ← tryQuickClose then return
    if ← qsTryExistsWitness brCands then return
  if !brQ1TypeInv2.isEmpty && !brSeqIdxs2.isEmpty then
    let mut brTypeBudget : Nat := 4
    let mut addedType := false
    for (fid, guard, body) in brQ1TypeInv2 do
      for t in brSeqIdxs2 do
        if brTypeBudget == 0 || (← getUnsolvedGoals).isEmpty then break
        let guardT := guard.instantiate1 t
        if let some gPrf ← qsTryProve guardT then
          qsAssertFact (Name.mkSimple s!"_vrml_q1tb_{brFactIdx}") (body.instantiate1 t) (mkApp2 (mkFVar fid) t gPrf)
          brFactIdx := brFactIdx + 1
          brTypeBudget := brTypeBudget - 1
          addedType := true
    if addedType then
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if ← tryQuickClose then return
  evalTactic (← `(tactic| all_goals try first | rfl | vrml_fast_omega | (left; constructor <;> vrml_fast_omega)))

open Lean Meta Elab Tactic in
/-- Fast 1-split loop-step induction path: when `LCtx` contains `v < bound + 1`
(e.g. `k < i + 1`, `b < i + 1`, `a < j + 1`), split `v < bound` ALONE first
(2 branches instead of 4–8!), immediately substitute `v = bound` in the
`¬ (v < bound)` branch, and close via `qsFinishBranch` (with at most 1 nested
split in the `v = bound` branch if needed). Saves 5x–10x heartbeats on large
loop-invariant preservations. -/
private def qsTryLoopStepFastPath : TacticM Bool := do
  -- Matches `v < bound + 1`, `v + 1 < bound + 1`, OR `v + 1 < bound + 2`
  -- (`stepPair? = some (lhs, substVar?, substRhs?, splitBound, baseBound)`).
  let stepPair? ← (← getMainGoal).withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``LT.lt, #[t, _, lhs, rhs]) =>
        if t.cleanupAnnotations.isConstOf ``Int then
          let lhs := lhs.cleanupAnnotations
          match rhs.cleanupAnnotations.getAppFnArgs with
          | (``HAdd.hAdd, #[_, _, _, _, bound, kExpr]) =>
            let bound := bound.cleanupAnnotations
            if !bound.hasLooseBVars && bound.int?.isNone then
              if kExpr.cleanupAnnotations.int? == some 1 then
                if lhs.isFVar then
                  return some (lhs, some lhs, some bound, bound, bound)
                else
                  match lhs.getAppFnArgs with
                  | (``HAdd.hAdd, #[_, _, _, _, vInner, oneL]) =>
                    if vInner.cleanupAnnotations.isFVar && oneL.cleanupAnnotations.int? == some 1 then
                      let bMinus1 ← mkAppM ``HSub.hSub #[bound, mkIntLit 1]
                      return some (lhs, some vInner.cleanupAnnotations, some bMinus1, bound, bound)
                  | _ => pure ()
              else if kExpr.cleanupAnnotations.int? == some 2 then
                if lhs.isFVar then
                  let bPlus1 ← mkAppM ``HAdd.hAdd #[bound, mkIntLit 1]
                  return some (lhs, some lhs, some bPlus1, bPlus1, bPlus1)
                else
                  match lhs.getAppFnArgs with
                  | (``HAdd.hAdd, #[_, _, _, _, vInner, oneL]) =>
                    if vInner.cleanupAnnotations.isFVar && oneL.cleanupAnnotations.int? == some 1 then
                      let bPlus1 ← mkAppM ``HAdd.hAdd #[bound, mkIntLit 1]
                      return some (lhs, some vInner.cleanupAnnotations, some bound, bPlus1, bound)
                  | _ => pure ()
          | _ => pure ()
      | _ => pure ()
    return none
  let some (lhs, substVar?, substRhs?, splitBound, bound) := stepPair? | return false
  let ltPred ← (← getMainGoal).withContext do mkAppM ``LT.lt #[lhs, splitBound]
  if (← qsTryProve ltPred).isSome then return false
  let negLtPred := mkApp (mkConst ``Not) ltPred
  if (← qsTryProve negLtPred).isSome then return false
  let finishStepBranch : TacticM Unit := do
    if ← tryQuickClose then return
    let subAnts ← qsCollectSplitAnts 1 #[ltPred]
    let savedBr ← Tactic.saveState
    -- Only skip heavy `qsBranchSubstEq`/`brQ1TypeInv2` when a nested split exists
    qsFinishBranch (light := !subAnts.isEmpty)
    if (← getUnsolvedGoals).isEmpty then return
    savedBr.restore
    if subAnts.isEmpty then throwError "step branch open"
    let (gA, gB) ← byCasesExpr `_vrml_step_sub subAnts[0]!
    for sg in [gA, gB] do
      setGoals [sg]
      let keep ← sg.withContext do
        let mut ks : Array FVarId := #[]
        for d in ← getLCtx do
          if d.userName.eraseMacroScopes == `_vrml_step_sub then
            ks := ks.push d.fvarId
        return ks
      if !keep.isEmpty then
        simpOtherHypsWith keep #[
          ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true,
          ``eq_self, ``ite_true, ``ite_false, ``dite_true, ``dite_false]
      let _ ← fireExactHypMP
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if !(← tryQuickClose) then
        qsFinishBranch
      unless (← getUnsolvedGoals).isEmpty do throwError "step sub open"
  let saved ← Tactic.saveState
  let ok ← tryCatchRuntimeEx (do
    let (gLt, gGe) ← byCasesExpr `_vrml_step_lt ltPred
    -- Branch 1: `lhs < bound`
    setGoals [gLt]
    finishStepBranch
    -- Branch 2: `¬ (lhs < bound)` -> `substVar = substRhs` (`v = bound` or `v = bound - 1`)
    setGoals [gGe]
    if let (some sv, some sr) := (substVar?, substRhs?) then
      let eqTy ← gGe.withContext do mkEq sv sr
      if let some eqPrf ← qsTryProve eqTy then
        let g' ← gGe.assert `_vrml_step_eq eqTy eqPrf
        let (eqFid, g'') ← g'.intro1
        try
          let gSub ← Lean.Meta.subst g'' eqFid
          setGoals [gSub]
        catch _ =>
          setGoals [g'']
          evalTactic (← `(tactic| try subst_vars))
      -- Also substitute an adjacent predecessor FVar `u = liveBound - 1` (e.g. `j = i + 1`
      -- after `j = idx` -> `i = idx - 1`) so `ranges[i]` and `ranges[idx - 1]` unify!
      -- Check which of `bound` / `sv` survived `subst` (when both are FVars, `subst`
      -- may eliminate `bound` in favor of `sv`!).
      let gNow ← getMainGoal
      let liveBound ← gNow.withContext do
        match bound with
        | .fvar bf =>
          if (← getLCtx).contains bf then return bound
          else return sv
        | _ => return bound
      let intFVars ← gNow.withContext do
        let mut vs : Array Expr := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          if (← instantiateMVars decl.type).cleanupAnnotations.isConstOf ``Int then
            let v := mkFVar decl.fvarId
            if v != liveBound && v != sv then
              vs := vs.push v
        return vs
      for v in intFVars do
        if (← getUnsolvedGoals).isEmpty then break
        let gCur ← getMainGoal
        let okV ← gCur.withContext do
          match v with | .fvar fv => return (← getLCtx).contains fv | _ => return false
        if !okV then continue
        let eqPredTy ← gCur.withContext do
          let bMinus1 ← mkAppM ``HSub.hSub #[liveBound, mkIntLit 1]
          mkEq v bMinus1
        if let some eqPredPrf ← qsTryProve eqPredTy then
          let g' ← gCur.assert `_vrml_step_pred_eq eqPredTy eqPredPrf
          let (eqFid, g'') ← g'.intro1
          try
            let gSub ← Lean.Meta.subst g'' eqFid
            setGoals [gSub]
          catch _ =>
            setGoals [g'']
          break
      evalTactic (← `(tactic|
        try simp only [
          Int.sub_add_cancel, Int.add_sub_cancel,
          Int.add_zero, Int.zero_add, Int.sub_zero,
          Vermilion.add_one_add_one] at *))
    finishStepBranch
    return (← getUnsolvedGoals).isEmpty)
    (fun _ => do saved.restore; return false)
  if !ok then saved.restore
  return ok

open Lean Meta Elab Tactic in
/-- Core single-subgoal symbolic quantifier saturation engine. -/
private partial def runQuantSaturateOne : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  -- Check exact hypothesis BEFORE `intros` so already-quantified hypotheses
  -- (`∀ i, ...`, `∀ x, ... ↔ ...`) close immediately without decomposing!
  if ← tryExactHyp then return
  -- Pre-`intros` complementary `if/else` fork shortcut: if target is a `∀`
  -- proposition (e.g. `spec_is_canonical_intervals` or `∀ x, A ↔ B`) and `LCtx`
  -- has a complementary arithmetic fork (`P → ...` and `¬ P → ...`), split `P`
  -- once, substitute branch equalities, normalize `(a + 1) + 1 = a + 2`, and
  -- check `tryExactHyp` on both branches BEFORE decomposing the `∀`!
  let tgtPre ← (← getMainGoal).withContext do
    return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if tgtPre.isForall && !tgtPre.isArrow then
    let forkAnts ← qsCollectSplitAnts 1 #[]
    if !forkAnts.isEmpty then
      let savedFork ← Tactic.saveState
      let okFork ← tryCatchRuntimeEx (do
        let (gA, gB) ← byCasesExpr `_vrml_qfork forkAnts[0]!
        for fg in [gA, gB] do
          setGoals [fg]
          let keepF ← fg.withContext do
            let mut ks : Array FVarId := #[]
            for d in ← getLCtx do
              if d.userName.eraseMacroScopes == `_vrml_qfork then
                ks := ks.push d.fvarId
            return ks
          if !keepF.isEmpty then
            simpOtherHypsWith keepF #[
              ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true,
              ``eq_self, ``ite_true, ``ite_false, ``dite_true, ``dite_false]
          let _ ← fireExactHypMP
          evalTactic (← `(tactic| try casesm* _ ∧ _))
          collapseInRangeEmods (allowOmega := true) (doReduceMod := true)
          evalTactic (← `(tactic| try subst_vars))
          evalTactic (← `(tactic|
            try simp only [
              Int.sub_add_cancel, Int.add_sub_cancel,
              Int.add_zero, Int.zero_add, Int.sub_zero,
              Vermilion.add_one_add_one, true_implies] at *))
          evalTactic (← `(tactic| try casesm* _ ∧ _))
          if !(← tryExactHyp) then
            throwError "pre-intro fork branch open"
        return (← getUnsolvedGoals).isEmpty)
        (fun _ => do savedFork.restore; return false)
      if okFork then return
      savedFork.restore
  -- Introduce `∀`, `→`, and `¬` (`Not P` is not introduced by bare `intros`!).
  let gStart ← getMainGoal
  for _ in List.range 6 do
    if (← getUnsolvedGoals).isEmpty then return
    evalTactic (← `(tactic| try intros))
    if (← getUnsolvedGoals).isEmpty then return
    let tgt ← (← getMainGoal).withContext do
      return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    if tgt.isAppOf ``Not then
      evalTactic (← `(tactic| intro _vrml_qnot))
    else
      break
  if (← getUnsolvedGoals).isEmpty then return
  -- Split `A ↔ B` under `∀`/`→` binders (e.g. `∀ x, spec_point_in_any x s1 ↔ spec_point_in_any x s2`)
  let tgtAfterIntro ← (← getMainGoal).withContext do
    return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if tgtAfterIntro.isAppOf ``Iff then
    evalTactic (← `(tactic| apply Iff.intro))
    let iffGs ← getGoals
    let mut remIff : List MVarId := []
    for ig in iffGs do
      setGoals [ig]
      runQuantSaturateOne
      remIff := remIff ++ (← getGoals)
    setGoals remIff
    return
  if ← tryQuickClose then return
  let didIntro := (← getMainGoal) != gStart
  if didIntro then
    let _ ← normalizeImpFalse
    evalTactic (← `(tactic| try casesm* _ ∧ _))
  let _ ← fireExactHypMP
  if (← getUnsolvedGoals).isEmpty then return
  -- Collapse nested `Vermilion.emod a b % c` (e.g. `(ptr % align) % 2^64`) once
  -- `0 < b ∧ b ≤ c` becomes provable after `fireExactHypMP` / `propagateBarePropHyps`.
  let hasEmodMod ← (← getMainGoal).withContext do
    let check (e : Expr) : Bool :=
      e.containsConst (· == ``Vermilion.emod) && e.containsConst (· == ``HMod.hMod)
    if check (← instantiateMVars (← getMainTarget)) then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if check (← instantiateMVars decl.type) then return true
    return false
  if hasEmodMod then
    evalTactic (← `(tactic| try simp (disch := vrml_fast_omega) only [Vermilion.vrml_emod_mod_of_le] at *))
    if (← getUnsolvedGoals).isEmpty then return
  if ← tryQuickClose then return
  -- Instantiate non-`Seq`-guarded 1-var quantifiers (e.g. `∀ x, inUnsignedRange 64 x → (A ↔ B)`)
  -- and run `fireExactHypMP` BEFORE `g.cases` unpacks (and destroys) `∃` hypotheses!
  let (preIntVars, _, _, _, preQ1Guarded, _, _, _) ← qsScanCtx
  let mut preAdded := false
  let mut preIdx : Nat := 0
  for (fid, guards, body) in preQ1Guarded do
    if preIdx ≥ 8 || (← getUnsolvedGoals).isEmpty then break
    if guards.size == 1 && (extractGuardSeq guards[0]!).isNone then
      for v in preIntVars do
        if preIdx ≥ 8 then break
        let guardT := guards[0]!.instantiate1 v
        if let some gPrf ← qsTryProve guardT then
          qsAssertFact (Name.mkSimple s!"_vrml_preq1_{preIdx}") (body.instantiate1 v) (mkApp2 (mkFVar fid) v gPrf)
          preIdx := preIdx + 1
          preAdded := true
  if preAdded then
    evalTactic (← `(tactic| try casesm* _ ∧ _))
    let _ ← fireExactHypMP
    if (← getUnsolvedGoals).isEmpty then return
    if ← tryQuickClose then return
  -- Apply modus ponens on `(∃ x, P x) → Q` (`choose_spec_*`) BEFORE unpacking `∃`
  -- so `Vermilion.chooseSpec P` receives its defining properties (beta-reduced!).
  let _ ← fireChooseSpecMP
  -- Unpack up to 4 existential hypotheses `∃ x : Int, ...`
  for _ in List.range 4 do
    let exFVar? ← (← getMainGoal).withContext do
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if ty.isAppOf ``Exists then
          return some decl.fvarId
      return none
    if let some fid := exFVar? then
      let g ← getMainGoal
      let sgs ← g.cases fid
      setGoals (sgs.toList.map (·.mvarId))
      evalTactic (← `(tactic| all_goals try casesm* _ ∧ _))
    else
      break
  if (← getUnsolvedGoals).isEmpty then return
  if didIntro then
    collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
    if (← getUnsolvedGoals).isEmpty then return
  let doSeqSimp ← hasSeqTransformOp
  if doSeqSimp then
    -- Pass 1: collapse `Seq.len_*` across relevant hypotheses first so
    -- `chooseSpec` predicates unify everywhere before `Seq.index_subrange` checks bounds.
    qsSimpSeq (lenOnly := true)
    qsSimpSeq (skipLen := true) (fullSeq := true)
    if (← getUnsolvedGoals).isEmpty then return
    let _ ← fireExactHypMP
    let _ ← fireChooseSpecMP
    let _ ← qsRewriteChooseSpecEqs
    qsRewriteSeqEqs
  if ← tryQuickClose then return
  -- Early existential witness search (before expensive O(n²) quantifier
  -- saturation!) whenever target is `∃`, using occurring `seqIdxs` + `intVars`.
  let tgtNow ← (← getMainGoal).withContext do
    return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if tgtNow.isAppOf ``Exists then
    let (eIntVars, eSeqIdxs, _, _, _, _, _, _) ← qsScanCtx
    let mut eCands : Array Expr := eSeqIdxs
    for v in eIntVars do
      if eCands.size < 16 && !eCands.any (· == v) then eCands := eCands.push v
    if ← qsTryExistsWitness eCands then return
    -- Fast 1-or-2-level complementary `if/else` fork witness search for `∃` goals
    -- (e.g. `spec_point_in_any` ↔ proofs with nested `if k < read_idx { if j < write_idx ... }`
    -- blocks): splits complementary arithmetic forks, fires `fireExactHypMP` +
    -- `fireChooseSpecMP`, and closes each leaf directly via `qsTryExistsWitnessDirect`
    -- BEFORE paying for O(n²) quantifier saturation!
    let tryCloseExistsLeaf : TacticM Bool := do
      let _ ← fireExactHypMP
      let csFired ← fireChooseSpecMP
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if csFired then
        if ← hasSeqTransformOp then
          qsSimpSeq (lenOnly := true)
      if ← tryQuickClose then return true
      let (lIntVars, lSeqIdxs, _, _, _, _, _, _) ← qsScanCtx
      let mut lCands : Array Expr := lSeqIdxs
      for v in lIntVars do
        if lCands.size < 16 && !lCands.any (· == v) then lCands := lCands.push v
      if ← qsTryExistsWitnessDirect lCands then return true
      return false
    let collectCompFork (exclude : Array Expr) : TacticM (Option Expr) := do
      let cands ← (← getMainGoal).withContext do
        let mut posA : Array Expr := #[]
        let mut negA : Array Expr := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          if !ty.isArrow then continue
          let body := ty.bindingBody!.cleanupAnnotations
          if body.isConstOf ``False then continue
          let ant := ty.bindingDomain!.cleanupAnnotations
          let (isNeg, norm) := match ant.getAppFnArgs with
            | (``Not, #[inner]) => (true, inner.cleanupAnnotations)
            | _ => (false, ant)
          match norm.getAppFnArgs with
          | (``LT.lt, _) | (``LE.le, _) | (``GT.gt, _) | (``GE.ge, _) | (``Eq, _) =>
            if !exclude.any (· == norm) then
              if isNeg then
                unless negA.any (· == norm) do negA := negA.push norm
              else
                unless posA.any (· == norm) do posA := posA.push norm
          | _ => pure ()
        return posA.filter fun a => negA.any (· == a)
      for a in cands do
        if (← qsTryProve a).isNone && (← qsTryProve (mkApp (mkConst ``Not) a)).isNone then
          return some a
      return none
    if let some ant1 ← collectCompFork #[] then
      let savedExFork ← Tactic.saveState
      let okExFork ← tryCatchRuntimeEx (do
        let (g1, g2) ← byCasesExpr `_vrml_exf1 ant1
        for bg in [g1, g2] do
          setGoals [bg]
          let keep1 ← bg.withContext do
            let mut ks : Array FVarId := #[]
            for d in ← getLCtx do
              if d.userName.eraseMacroScopes == `_vrml_exf1 then ks := ks.push d.fvarId
            return ks
          if !keep1.isEmpty then
            simpOtherHypsWith keep1 #[
              ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true,
              ``eq_self, ``ite_true, ``ite_false, ``dite_true, ``dite_false]
          if ← tryCloseExistsLeaf then continue
          let some ant2 ← collectCompFork #[ant1] | throwError "exfork leaf open"
          let (g2a, g2b) ← byCasesExpr `_vrml_exf2 ant2
          for bg2 in [g2a, g2b] do
            setGoals [bg2]
            let keep2 ← bg2.withContext do
              let mut ks : Array FVarId := #[]
              for d in ← getLCtx do
                if d.userName.eraseMacroScopes == `_vrml_exf2 then ks := ks.push d.fvarId
              return ks
            if !keep2.isEmpty then
              simpOtherHypsWith keep2 #[
                ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true,
                ``eq_self, ``ite_true, ``ite_false, ``dite_true, ``dite_false]
            if !(← tryCloseExistsLeaf) then throwError "exfork lvl2 leaf open"
        setGoals []
        return true)
        (fun _ => do savedExFork.restore; return false)
      if okExFork then return
      savedExFork.restore
  -- Fast 1-split loop-step induction path (`v < bound + 1` -> `v < bound` vs `v = bound`)
  -- runs BEFORE expensive O(n²) quantifier saturation on loop-invariant goals!
  if ← qsTryLoopStepFastPath then return
  let (intVars, seqIdxs, goalIntTerms, q1Unguarded, q1Guarded, q1TypeInv, q2Adj, q2Pair) ← qsScanCtx
  let mut cands : Array Expr := seqIdxs
  for v in intVars do
    if cands.size < 18 && !cands.any (· == v) then
      cands := cands.push v
  for gt in goalIntTerms do
    if cands.size < 20 && !cands.any (· == gt) then
      cands := cands.push gt
  let zeroExpr : Expr := mkIntLit 0
  if !seqIdxs.isEmpty && cands.size < 20 && !cands.any (· == zeroExpr) then
    cands := cands.push zeroExpr
  let oneExpr : Expr := mkIntLit 1
  let mut budget : Nat := 48
  let mut factIdx : Nat := 0
  -- 1. Unguarded 1-var `∀ x : Int, P x`
  for (fid, body) in q1Unguarded do
    for v in intVars do
      if budget == 0 then break
      qsAssertFact (Name.mkSimple s!"_vrml_q1u_{factIdx}") (body.instantiate1 v) (mkApp (mkFVar fid) v)
      factIdx := factIdx + 1
      budget := budget - 1
  -- 2. Guarded 1-var `∀ x : Int, G1 x → ... → P x` (per-quantifier cap, restrict Seq-guarded to `seqIdxs`!)
  for (fid, guards, body) in q1Guarded do
    if budget == 0 then break
    let q1Pool ← if guards.size == 1 && !seqIdxs.isEmpty && (extractGuardSeq guards[0]!).isSome then
      pure seqIdxs
    else
      pure cands
    let mut q1Tries : Nat := 0
    for t in q1Pool do
      if budget == 0 || q1Tries ≥ 6 then break
      q1Tries := q1Tries + 1
      let mut gPrfs : Array Expr := #[]
      let mut allOk := true
      for gd in guards do
        let guardT := gd.instantiate1 t
        if let some gPrf ← qsTryProve guardT then
          gPrfs := gPrfs.push gPrf
        else
          allOk := false
          break
      if allOk then
        qsAssertFact (Name.mkSimple s!"_vrml_q1_{factIdx}") (body.instantiate1 t) (mkAppN (mkApp (mkFVar fid) t) gPrfs)
        factIdx := factIdx + 1
        budget := budget - 1
  if factIdx > 0 then
    evalTactic (← `(tactic| try casesm* _ ∧ _))
    if doSeqSimp then
      qsSimpSeq
    let _ ← fireExactHypMP
    let _ ← normalizeImpFalse
    collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
    -- Rewrite any local no-overflow clip equality `h : (e % M) = e` / `Vermilion.emod e M = e`
    -- (strictly size-decreasing, e.g. loop invariants carrying `pa_end % 2^64 = pa_end`).
    if !(← getUnsolvedGoals).isEmpty then
      let gM ← getMainGoal
      let modEqFids ← gM.withContext do
        let mut out : Array FVarId := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          match ty.getAppFnArgs with
          | (``Eq, #[_, lhs, rhs]) =>
            let isModSelf := match lhs.cleanupAnnotations.getAppFnArgs with
              | (``HMod.hMod, #[_, _, _, _, a, _]) => a.cleanupAnnotations == rhs.cleanupAnnotations
              | (``Vermilion.emod, #[a, _]) => a.cleanupAnnotations == rhs.cleanupAnnotations
              | _ => false
            if isModSelf then out := out.push decl.fvarId
          | _ => pure ()
        return out
      if !modEqFids.isEmpty then
        let (ctxM, toSimpM) ← gM.withContext do
          let mut st : SimpTheorems := {}
          for fid in modEqFids do
            st ← st.add (.fvar fid) #[] (mkFVar fid)
          let mut fids : Array FVarId := #[]
          for decl in ← getLCtx do
            unless decl.isImplementationDetail || modEqFids.contains decl.fvarId do
              fids := fids.push decl.fvarId
          return (← Simp.mkContext { failIfUnchanged := false } #[st], fids)
        match (← simpGoal gM ctxM (simplifyTarget := true) (fvarIdsToSimp := toSimpM)).1 with
        | none => replaceMainGoal []; return
        | some (_, gM') => replaceMainGoal [gM']
    let _ ← fireChooseSpecMP
    let _ ← qsRewriteChooseSpecEqs
    qsRewriteSeqEqs
    if ← tryQuickClose then return
  -- 3. Guarded 2-var adjacent `∀ i j : Int, (... ∧ j = i + 1 ∧ ...) → P i j`
  let mut q2aAdded := false
  for (fid, guard, body) in q2Adj do
    if budget == 0 then break
    let adjCands ← qsFilterSeqCands guard body seqIdxs intVars
    let mut q2aTries : Nat := 0
    for t in adjCands do
      if budget == 0 || q2aTries ≥ 12 then break
      let tPlus1 ← (← getMainGoal).withContext do mkAppM ``HAdd.hAdd #[t, oneExpr]
      let tMinus1 ← (← getMainGoal).withContext do mkAppM ``HSub.hSub #[t, oneExpr]
      for (a, b) in #[(t, tPlus1), (tMinus1, t)] do
        if budget == 0 || q2aTries ≥ 12 then break
        q2aTries := q2aTries + 1
        let guardT := guard.instantiateRev #[a, b]
        if let some gPrf ← qsTryProve guardT then
          qsAssertFact (Name.mkSimple s!"_vrml_q2a_{factIdx}") (body.instantiateRev #[a, b]) (mkApp3 (mkFVar fid) a b gPrf)
          factIdx := factIdx + 1
          budget := budget - 1
          q2aAdded := true
  if q2aAdded then
    evalTactic (← `(tactic| try casesm* _ ∧ _))
    if ← tryQuickClose then return
  -- 4. Guarded 2-var general pairs `∀ a b : Int, G a b → P a b` (per-quantifier cap)
  for (fid, guard, body) in q2Pair do
    if budget == 0 then break
    let pairCandsAll ← qsFilterSeqCands guard body seqIdxs intVars
    let pairCands := pairCandsAll.extract 0 (min pairCandsAll.size 4)
    let mut q2pTries : Nat := 0
    let mut addedThisQ := false
    for t1 in pairCands do
      for t2 in pairCands do
        if budget == 0 || q2pTries ≥ 8 then break
        if t1 == t2 then continue
        q2pTries := q2pTries + 1
        let guardT := guard.instantiateRev #[t1, t2]
        if let some gPrf ← qsTryProve guardT then
          qsAssertFact (Name.mkSimple s!"_vrml_q2p_{factIdx}") (body.instantiateRev #[t1, t2]) (mkApp3 (mkFVar fid) t1 t2 gPrf)
          factIdx := factIdx + 1
          budget := budget - 1
          addedThisQ := true
    if addedThisQ then
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if ← tryQuickClose then return
  -- 4b. Synthetic per-element type invariants (`vrml_i*`) on occurring `seqIdxs`
  if !q1TypeInv.isEmpty && !seqIdxs.isEmpty then
    let mut typeBudget : Nat := 6
    for (fid, guard, body) in q1TypeInv do
      for t in seqIdxs do
        if typeBudget == 0 then break
        let guardT := guard.instantiate1 t
        if let some gPrf ← qsTryProve guardT then
          qsAssertFact (Name.mkSimple s!"_vrml_q1t_{factIdx}") (body.instantiate1 t) (mkApp2 (mkFVar fid) t gPrf)
          factIdx := factIdx + 1
          typeBudget := typeBudget - 1
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
  if (← getUnsolvedGoals).isEmpty then return
  -- Second pass for curried 1-var quantifiers whose guard needed `q1TypeInv`
  if !q1TypeInv.isEmpty && !goalIntTerms.isEmpty then
    for (fid, guards, body) in q1Guarded do
      if guards.size < 2 then continue
      for t in goalIntTerms do
        if budget == 0 then break
        let mut gPrfs : Array Expr := #[]
        let mut allOk := true
        for gd in guards do
          let guardT := gd.instantiate1 t
          if let some gPrf ← qsTryProve guardT then
            gPrfs := gPrfs.push gPrf
          else
            allOk := false
            break
        if allOk then
          qsAssertFact (Name.mkSimple s!"_vrml_q1g_{factIdx}") (body.instantiate1 t) (mkAppN (mkApp (mkFVar fid) t) gPrfs)
          factIdx := factIdx + 1
          budget := budget - 1
    evalTactic (← `(tactic| try casesm* _ ∧ _))
  let _ ← fireExactHypMP
  let _ ← fireChooseSpecMP
  qsRewriteSeqEqs
  if ← tryQuickClose then return
  -- 5b. Pure MetaM existential witness search (handles `chooseSpec` without `delab`!)
  if ← qsTryExistsWitness cands then return
  -- 5c. Fire already-provable arrow guards BEFORE collecting splits so nested
  -- `if/else` forks (e.g. `(¬ s.len = 0) → (s.len = 1 → ...)`) surface at top level!
  let _ ← qsBranchMP "_vrml_mp0"
  if (← getUnsolvedGoals).isEmpty then return
  -- 6. Apply level-1 (and level-2 nested) branch splits, then `qsFinishBranch`
  let impAnts ← qsCollectSplitAnts 2 #[]
  if !impAnts.isEmpty then
    let saved ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (do
      let mut splitNames : Array Name := #[]
      for (ant, idx) in impAnts.zipIdx do
        let hName := Name.mkSimple s!"_vrml_qs_split_{idx}"
        splitNames := splitNames.push hName
        let curGs ← getGoals
        let mut nxtGs : List MVarId := []
        for cg in curGs do
          setGoals [cg]
          let (g1, g2) ← byCasesExpr hName ant
          nxtGs := nxtGs ++ [g1, g2]
        setGoals nxtGs
      let mut postSplitGoals : List MVarId := []
      for sg in (← getGoals) do
        setGoals [sg]
        let keepFVars ← sg.withContext do
          let mut ks : Array FVarId := #[]
          for decl in ← getLCtx do
            if splitNames.contains decl.userName.eraseMacroScopes then
              ks := ks.push decl.fvarId
          return ks
        if !keepFVars.isEmpty then
          simpOtherHypsWith keepFVars #[
            ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true,
            ``eq_self, ``ite_true, ``ite_false, ``dite_true, ``dite_false,
            ``if_pos, ``if_neg, ``dif_pos, ``dif_neg]
        let _ ← fireExactHypMP
        let _ ← fireChooseSpecMP
        evalTactic (← `(tactic| try casesm* _ ∧ _))
        if ← tryQuickClose then continue
        postSplitGoals := postSplitGoals ++ (← getGoals)
      setGoals postSplitGoals
      let mut lvl2Goals : List MVarId := []
      for bg in (← getGoals) do
        setGoals [bg]
        let _ ← normalizeImpFalse
        let _ ← propagateBarePropHyps
        if (← getUnsolvedGoals).isEmpty then continue
        let lvl2Ants ← qsCollectSplitAnts 1 impAnts
        if !lvl2Ants.isEmpty then
          let ant2 := lvl2Ants[0]!
          let (g2a, g2b) ← byCasesExpr `_vrml_qs_split2 ant2
          for sg2 in [g2a, g2b] do
            setGoals [sg2]
            let keep2 ← sg2.withContext do
              let mut ks : Array FVarId := #[]
              for decl in ← getLCtx do
                if decl.userName.eraseMacroScopes == `_vrml_qs_split2 then
                  ks := ks.push decl.fvarId
              return ks
            if !keep2.isEmpty then
              simpOtherHypsWith keep2 #[
                ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true,
                ``eq_self, ``ite_true, ``ite_false, ``dite_true, ``dite_false,
                ``if_pos, ``if_neg, ``dif_pos, ``dif_neg]
            lvl2Goals := lvl2Goals ++ (← getGoals)
        else
          lvl2Goals := lvl2Goals ++ (← getGoals)
      setGoals lvl2Goals
      evalTactic (← `(tactic| all_goals try vrml_fast_omega))
      let openGoals ← getGoals
      for og in openGoals do
        setGoals [og]
        qsFinishBranch
        if !(← getUnsolvedGoals).isEmpty then
          return false
      setGoals []
      return true)
      (fun _ => do saved.restore; return false)
    if ok then return
    saved.restore
  qsFinishBranch

open Lean Meta Elab Tactic in
/-- Symbolic quantifier-instantiation rung (`quant_saturate`): runs shared
hypothesis normalization (`normalizeImpFalse`, `reduceIteAccessors`,
`collapseInRangeEmods`) ONCE before splitting top-level `Iff`, non-dependent
arrows (`P → (A ∧ B)`), and `And` conjuncts (keeping conjunctive bodies under
`∀ x : Int` intact so they share a single `x < bound` split!), then runs
`runQuantSaturateOne` on each subgoal. -/
elab "vrml_quant_saturate" : tactic => do
  let _ ← normalizeImpFalse
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  let _ ← reduceIteAccessors
  if (← getUnsolvedGoals).isEmpty then return
  let _ ← normalizeImpFalse
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  injectSeqLenNonneg
  collapseInRangeEmods (allowOmega := true)
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    try simp only [
      Int.sub_add_cancel, Int.add_sub_cancel,
      Int.add_zero, Int.zero_add, Int.sub_zero,
      Vermilion.add_one_add_one,
      and_true, true_and, not_not, true_implies] at *))
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  -- If `ite`/`dite` over a `Seq.len` remains after `collapseInRangeEmods`
  -- (e.g. unfolded recursive spec fn over `subrange 0 (emod (idx + 1) usizeMod)`),
  -- collapse `Seq.len` and re-run `reduceIteAccessors` so `dite` guards decide
  -- without case splitting!
  let hasSeqLenIte ← (← getMainGoal).withContext do
    let check (e : Expr) : Bool :=
      e.containsConst (fun n => n == ``ite || n == ``dite) &&
      e.containsConst (· == ``Vermilion.Seq.len)
    if check (← instantiateMVars (← getMainTarget)) then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if check (← instantiateMVars decl.type) then return true
    return false
  if hasSeqLenIte then
    if ← hasSeqTransformOp then
      qsSimpSeq (lenOnly := true)
    let _ ← reduceIteAccessors
    if (← getUnsolvedGoals).isEmpty then return
  let g0 ← getMainGoal
  -- If target or hypotheses contain reduced struct projections (e.g. `s.last.1`, `s.last.2`
  -- after unfolding a recursive spec like `spec_sum_interval_lens`), unfold that
  -- struct's `get_*` accessors across ALL hypotheses so `x.1` and `get_lo x` unify!
  let projStructs ← g0.withContext do
    let tgt ← instantiateMVars (← g0.getType)
    let mut out : Array Name := #[]
    let mut stack : Array Expr := #[tgt]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      stack := stack.push (← instantiateMVars decl.type)
    let mut steps : Nat := 0
    while stack.size > 0 && steps < 8000 do
      steps := steps + 1
      let e := stack.back!.cleanupAnnotations
      stack := stack.pop
      match e with
      | .proj sName _ b =>
        unless out.contains sName do out := out.push sName
        stack := stack.push b
      | .app f a => stack := (stack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b => stack := stack.push b
      | _ => pure ()
    return out
  if !projStructs.isEmpty then
    let projAccNames ← collectDatatypeAccessorNames g0 (some projStructs)
    if !projAccNames.isEmpty then
      let projTerms ← projAccNames.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      let projSep : Syntax.TSepArray [`Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," :=
        Syntax.TSepArray.ofElems (projTerms.map fun s => ⟨s.raw⟩)
      evalTactic (← `(tactic| try dsimp only [$projSep,*] at *))
  -- If `vrml_unfold_rec_hyps` unfolded a recursive spec hypothesis (`_vrml_rec_*`),
  -- collapse `Seq.dropLast`/`Seq.last`/`Seq.subrange` and check for a dead-branch
  -- arithmetic contradiction (`exfalso; vrml_fast_omega`) BEFORE splitting `And`/`Iff`!
  let hasRecHyp ← (← getMainGoal).withContext do
    for decl in ← getLCtx do
      if decl.userName.toString.startsWith "_vrml_rec_" then return true
    return false
  if hasRecHyp then
    if ← hasSeqTransformOp then
      qsSimpSeq (fullSeq := true)
    qsRewriteSeqEqs
    let savedDead ← Tactic.saveState
    let closedDead ← tryCatchRuntimeEx (do
      evalTactic (← `(tactic| (exfalso; vrml_fast_omega)))
      return (← getUnsolvedGoals).isEmpty)
      (fun _ => do savedDead.restore; return false)
    if closedDead then return
    savedDead.restore
  let g0 ← getMainGoal
  let ctorTypes ← collectConstructedTypeNames g0
  let accNames ← collectDatatypeAccessorNames g0 (some ctorTypes)
  let preCtx ← g0.withContext do
    let mut st : SimpTheorems ← addAccessorLemmas {} accNames
    for c in #[``false_iff, ``iff_false, ``true_iff, ``iff_true,
               ``and_true, ``true_and, ``and_false, ``false_and,
               ``not_true_eq_false, ``not_false_eq_true, ``not_not,
               ``true_implies, ``false_implies, ``forall_const] do
      st ← st.addConst c
    Simp.mkContext { failIfUnchanged := false } #[st]
  match (← simpGoal g0 preCtx (simplifyTarget := true) (fvarIdsToSimp := #[])).1 with
  | none => replaceMainGoal []; return
  | some (_, g1) => replaceMainGoal [g1]
  evalTactic (← `(tactic|
    try simp only [
      false_iff, iff_false, true_iff, iff_true,
      and_true, true_and, and_false, false_and,
      not_true_eq_false, not_false_eq_true, not_not,
      true_implies, false_implies, forall_const]))
  if (← getUnsolvedGoals).isEmpty then return
  -- Split top-level `Iff`, non-dependent `P → ...` arrows, and `And` conjuncts
  -- WITHOUT descending into `∀ x : Int, ...` binders!
  evalTactic (← `(tactic| try apply Iff.intro))
  for _ in List.range 10 do
    let curGs ← getGoals
    let mut nxtGs : List MVarId := []
    let mut changed := false
    for cg in curGs do
      setGoals [cg]
      let tgt ← cg.withContext do
        return (← instantiateMVars (← cg.getType)).cleanupAnnotations
      if tgt.isAppOf ``And then
        evalTactic (← `(tactic| repeat' apply And.intro))
        nxtGs := nxtGs ++ (← getGoals)
        changed := true
      else if tgt.isArrow then
        let (_, g') ← cg.intro1
        nxtGs := nxtGs ++ [g']
        changed := true
      else
        nxtGs := nxtGs ++ [cg]
    setGoals nxtGs
    if !changed then break
  let goals ← getGoals
  let mut rem : List MVarId := []
  for g in goals do
    setGoals [g]
    runQuantSaturateOne
    rem := rem ++ (← getGoals)
  setGoals rem

/-- Node count of an `Expr`, computed with an explicit heap-allocated
worklist (never native recursion) and stopped once `cap` is reached, so
measuring a pathologically deep term is itself bounded and cannot
overflow the stack. -/
partial def exprSizeCapped (root : Lean.Expr) (cap : Nat) : Nat := Id.run do
  let mut count := 0
  let mut stack : Array Lean.Expr := #[root]
  while stack.size > 0 do
    if count ≥ cap then return cap
    let e := stack.back!
    stack := stack.pop
    count := count + 1
    match e with
    | .app f a => stack := (stack.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
    | .letE _ t v b _ => stack := ((stack.push t).push v).push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return count

/-- Above this many `Expr` nodes, the automation ladder refuses a goal
outright rather than feeding it to rungs whose native-recursive traversal
(`simp`/`grind`/`whnf`) would overflow the process stack and SIGABRT the
whole build (dalek-lite DL8: `mul`/`pow2k`, issue #51). Such a goal is the
issue-#39 megabyte shape; failing fast here makes it a legible, twinnable
interactive obligation instead of a crash. Far above any goal the ladder
closes today (measured: the largest auto-closed field_u64 goals are
~10^4 nodes). -/
def vrmlGoalNodeCap : Nat := 100000

/-- Above this many hypotheses, the ladder refuses a goal rather than let
`nlinarith`'s O(n²) product generation recurse the native stack into a
SIGABRT (dalek-lite DL8 `mul`: 208 hyps, issue #51). Well above the
hypothesis telescopes of goals the ladder closes today (`sub` 66,
`reduce` 39, `add` 23). -/
def vrmlHypCap : Nat := 80

open Lean Meta Elab Tactic in
/-- Fast `simp_disch_omega` helper: collapses in-range `emod` and `Seq`
rewrites across hypotheses and goal with pure `omega`, then reduces any
constructed datatype predicates/accessors (`Option.is_Some (Some x)`, etc.)
and checks `rfl | assumption | omega` before falling back to full
`simp (disch := vrml_side_omega) [*]`. -/
elab "vrml_simp_disch_omega" : tactic => do
  let _ ← reduceIteAccessors
  if (← getUnsolvedGoals).isEmpty then return
  injectSeqLenNonneg
  collapseInRangeEmods (allowOmega := true)
  if (← getUnsolvedGoals).isEmpty then return
  if ← hasSeqTransformOp then
    evalTactic (← `(tactic|
      try simp (disch := vrml_fast_omega) only [
        Vermilion.Seq.len_subrange, Vermilion.Seq.len_dropLast,
        Vermilion.Seq.len_push, Vermilion.Seq.len_update,
        Vermilion.Seq.index_dropLast, Vermilion.Seq.index_dropLast_of_lt_len,
        Vermilion.Seq.index_subrange, Vermilion.Seq.subrange_all,
        Vermilion.Seq.subrange_zero_of_eq_len,
        Vermilion.Seq.index_update_same, Vermilion.Seq.index_update_other,
        Vermilion.Seq.dropLast_push, Vermilion.Seq.last_push,
        Vermilion.Seq.dropLast_subrange, Vermilion.Seq.dropLast_subrange_succ,
        Vermilion.Seq.last_subrange, Vermilion.Seq.last_subrange_succ,
        if_pos, if_neg] at *))
    if (← getUnsolvedGoals).isEmpty then return
    let _ ← reduceIteAccessors
    if (← getUnsolvedGoals).isEmpty then return
  if ← tryFastOmega then return
  let g0 ← getMainGoal
  let ctorTypes ← collectConstructedTypeNames g0
  let accNames ← collectDatatypeAccessorNames g0 (some ctorTypes)
  let fastOk ← tryTactic? (do
    if !accNames.isEmpty then
      let accTerms ← accNames.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      let accSep : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," :=
        Syntax.TSepArray.ofElems (accTerms.map fun s => ⟨s.raw⟩)
      evalTactic (← `(tactic|
        try simp only [$accSep,*, and_true, true_and, and_false, false_and,
          not_true_eq_false, not_false_eq_true, false_implies, true_implies,
          not_not, iff_true, true_iff, iff_false, false_iff, iff_self]))
    else
      evalTactic (← `(tactic|
        try simp only [and_true, true_and, and_false, false_and,
          not_true_eq_false, not_false_eq_true, false_implies, true_implies,
          not_not, iff_true, true_iff, iff_false, false_iff, iff_self]))
    evalTactic (← `(tactic| try intros))
    evalTactic (← `(tactic| repeat' apply And.intro))
    evalTactic (← `(tactic| all_goals first | rfl | vrml_fast_omega | (left; constructor <;> vrml_fast_omega) | omega | assumption))
    unless (← getUnsolvedGoals).isEmpty do
      throwError "fast simp_disch_omega left goals")
  if fastOk.isSome && (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    ((try simp (disch := vrml_side_omega) [Vermilion.emod_emod_of_le, *]); (try first | vrml_fast_omega | omega))))

open Lean Meta Elab Tactic in
/-- Pure kernel-checked bitwise boolean-algebra decision rung (`bitvec_bitwise`):
proves equalities and implications over `Vermilion.Bits.{band,bor,bxor}` (and
bitwise NOT `bxor w x (2^w - 1)`) at any fixed width `w ∈ {8, 16, 32, 64}` by
lifting to `BitVec w`, reducing pointwise via `BitVec.eq_of_getLsbD_eq`, and
case-splitting the distinct symbolic `Bool` bit atoms (capped at 6 atoms).
Zero `bv_decide`, zero custom axioms, zero Z3. -/
elab "vrml_bitvec_bitwise" : tactic => do
  let hasBitwise (e : Expr) : Bool :=
    e.containsConst (fun n => n == ``Vermilion.Bits.band || n == ``Vermilion.Bits.bor || n == ``Vermilion.Bits.bxor)
  let hasShift (e : Expr) : Bool :=
    e.containsConst (fun n => n == ``Vermilion.Bits.shl || n == ``Vermilion.Bits.shr)
  let tgt0 ← (← getMainGoal).withContext do instantiateMVars (← getMainTarget)
  if !hasBitwise tgt0 || hasShift tgt0 then
    throwError "bitvec_bitwise: target is not a pure bitwise boolean goal"
  evalTactic (← `(tactic| ((try intros); (try casesm* _ ∧ _); repeat' apply And.intro)))
  let goals ← getGoals
  let mut rem : List MVarId := []
  for g in goals do
    setGoals [g]
    let savedG ← Tactic.saveState
    let closed ← tryCatchRuntimeEx (do
      let parseNatLit (e : Expr) : Option Nat :=
        let e := e.cleanupAnnotations
        match e.nat? with
        | some n => some n
        | none =>
          match e.getAppFnArgs with
          | (``OfNat.ofNat, #[_, nE, _]) => nE.rawNatLit?
          | _ => none
      let tgt ← (← getMainGoal).withContext do
        pure (← instantiateMVars (← getMainTarget)).cleanupAnnotations
      if !hasBitwise tgt then
        let ok ← tryTactic? (evalTactic (← `(tactic| first | rfl | assumption | vrml_fast_omega)))
        return ok.isSome && (← getUnsolvedGoals).isEmpty
      let (``Eq, #[ty, lhs, rhs]) := tgt.getAppFnArgs | return false
      if !ty.isConstOf ``Int then return false
      if !hasBitwise lhs && !hasBitwise rhs then return false
      if hasShift lhs || hasShift rhs then return false
      -- Extract bit-width literal `(w, wE)` from first `Bits.{band,bor,bxor} wE` in target.
      let findWidth (root : Expr) : Option (Nat × Expr) := Id.run do
        let mut st : Array Expr := #[root]
        let mut steps : Nat := 0
        while st.size > 0 && steps < 2000 do
          steps := steps + 1
          let e := st.back!.cleanupAnnotations
          st := st.pop
          match e.getAppFnArgs with
          | (``Vermilion.Bits.band, #[wE, _, _])
          | (``Vermilion.Bits.bor, #[wE, _, _])
          | (``Vermilion.Bits.bxor, #[wE, _, _]) =>
            if let some w := parseNatLit wE then return some (w, wE)
          | _ => pure ()
          match e with
          | .app f a => st := (st.push f).push a
          | .mdata _ b => st := st.push b
          | _ => pure ()
        return none
      let some (w, wE) := findWidth tgt | return false
      if w != 8 && w != 16 && w != 32 && w != 64 then return false
      -- Helper: prove `0 ≤ e` and `e < (2 : Int) ^ w` for `lhs` and `rhs`.
      let proveInWidth (e : Expr) : TacticM (Option (Expr × Expr)) := do
        let curG ← getMainGoal
        -- O(1) head-constant match for `Bits.{band,bor,bxor}` (avoids unfolding
        -- `BitVec.ofInt` during unification against non-bit terms like `0`).
        let direct? ← curG.withContext do
          match e.cleanupAnnotations.getAppFnArgs with
          | (``Vermilion.Bits.band, #[wA, a, b]) =>
            if wA == wE then
              return some (mkApp3 (mkConst ``Vermilion.Bits.band_nonneg) wA a b,
                           mkApp3 (mkConst ``Vermilion.Bits.band_lt) wA a b)
            else return none
          | (``Vermilion.Bits.bor, #[wA, a, b]) =>
            if wA == wE then
              return some (mkApp3 (mkConst ``Vermilion.Bits.bor_nonneg) wA a b,
                           mkApp3 (mkConst ``Vermilion.Bits.bor_lt) wA a b)
            else return none
          | (``Vermilion.Bits.bxor, #[wA, a, b]) =>
            if wA == wE then
              return some (mkApp3 (mkConst ``Vermilion.Bits.bxor_nonneg) wA a b,
                           mkApp3 (mkConst ``Vermilion.Bits.bxor_lt) wA a b)
            else return none
          | _ => return none
        if direct?.isSome then return direct?
        let (p0, p1) ← curG.withContext do
          let zeroInt ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none]
          let twoInt ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 2), none]
          let powW ← mkAppM ``HPow.hPow #[twoInt, wE]
          pure (← mkAppM ``LE.le #[zeroInt, e], ← mkAppM ``LT.lt #[e, powW])
        let proveOne (p : Expr) : TacticM (Option Expr) := do
          let saved ← Tactic.saveState
          tryCatchRuntimeEx (do
            let origGoals ← getGoals
            let m ← (← getMainGoal).withContext do mkFreshExprMVar p
            setGoals [m.mvarId!]
            evalTactic (← `(tactic|
              first
                | (norm_num; done)
                | ((try simp only [Int.reducePow]); vrml_fast_omega)
                | (norm_num; omega)))
            if (← getUnsolvedGoals).isEmpty then
              let prf ← instantiateMVars m
              setGoals origGoals
              return some prf
            else
              saved.restore
              return none)
            (fun _ => do saved.restore; return none)
        let some h0 ← proveOne p0 | return none
        let some h1 ← proveOne p1 | return none
        return some (h0, h1)
      let some (hL0, hL1) ← proveInWidth lhs | return false
      let some (hR0, hR1) ← proveInWidth rhs | return false
      -- Lift relevant `Int` equality hypotheses involving `Bits` to `BitVec.ofInt wE`.
      let liftHyps ← (← getMainGoal).withContext do
        let mut out : Array (FVarId × Expr × Expr) := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          let dty := (← instantiateMVars decl.type).cleanupAnnotations
          match dty.getAppFnArgs with
          | (``Eq, #[t, a, b]) =>
            if t.isConstOf ``Int && (hasBitwise a || hasBitwise b) && !(hasShift a || hasShift b) then
              out := out.push (decl.fvarId, a, b)
          | _ => pure ()
        return out
      let mut bvHypNames : Array Name := #[]
      let mut hIdx : Nat := 0
      for (fid, a, b) in liftHyps do
        let curG ← getMainGoal
        let (bvEqTy, bvEqPrf) ← curG.withContext do
          let fn := mkApp (mkConst ``BitVec.ofInt) wE
          let lhsBv := mkApp fn a
          let rhsBv := mkApp fn b
          let eqTy ← mkEq lhsBv rhsBv
          let prf ← mkCongrArg fn (mkFVar fid)
          pure (eqTy, prf)
        let hName := Name.mkSimple s!"_vrml_bv_h_{hIdx}"
        hIdx := hIdx + 1
        let g' ← curG.assert hName bvEqTy bvEqPrf
        let (_, g'') ← g'.intro1P
        replaceMainGoal [g'']
        bvHypNames := bvHypNames.push hName
      -- Apply `eq_of_ofInt_eq wE hL0 hL1 hR0 hR1` to turn goal into `BitVec.ofInt wE lhs = BitVec.ofInt wE rhs`.
      let curG ← getMainGoal
      let eqGoal ← curG.withContext do
        let fn := mkApp (mkConst ``BitVec.ofInt) wE
        mkEq (mkApp fn lhs) (mkApp fn rhs)
      let mEq ← curG.withContext do mkFreshExprMVar eqGoal
      let stepPrf ← curG.withContext do
        mkAppOptM ``Vermilion.Bits.eq_of_ofInt_eq
          #[some wE, some lhs, some rhs, some hL0, some hL1, some hR0, some hR1, some mEq]
      curG.assign stepPrf
      replaceMainGoal [mEq.mvarId!]
      evalTactic (← `(tactic|
        simp only [Vermilion.Bits.ofInt_band, Vermilion.Bits.ofInt_bor,
          Vermilion.Bits.ofInt_bxor, Vermilion.Bits.ofInt_zero,
          Vermilion.Bits.ofInt_allOnes_8, Vermilion.Bits.ofInt_allOnes_16,
          Vermilion.Bits.ofInt_allOnes_32, Vermilion.Bits.ofInt_allOnes_64,
          BitVec.xor_allOnes] at *))
      evalTactic (← `(tactic| (apply BitVec.eq_of_getLsbD_eq; intro _vrml_bvi _vrml_bvhi)))
      -- Specialize every lifted `BitVec` hypothesis at `_vrml_bvi`.
      let bvHypsNow ← (← getMainGoal).withContext do
        let mut out : Array FVarId := #[]
        for decl in ← getLCtx do
          if decl.userName.toString.startsWith "_vrml_bv_h_" then
            out := out.push decl.fvarId
        return out
      let (bviFVar, bvhiFVar) ← (← getMainGoal).withContext do
        let mut bi : Option FVarId := none
        let mut bhi : Option FVarId := none
        for decl in ← getLCtx do
          let base := decl.userName.eraseMacroScopes
          if base == `_vrml_bvi then bi := some decl.fvarId
          else if base == `_vrml_bvhi then bhi := some decl.fvarId
        return (bi, bhi)
      let some bviFid := bviFVar | return false
      let some bvhiFid := bvhiFVar | return false
      let mut bIdx : Nat := 0
      for fid in bvHypsNow do
        let curG ← getMainGoal
        let (bitTy, bitPrf) ← curG.withContext do
          let fn ← withLocalDeclD `x (mkApp (mkConst ``BitVec) wE) fun x => do
            let body ← mkAppM ``BitVec.getLsbD #[x, mkFVar bviFid]
            mkLambdaFVars #[x] body
          let prf ← mkCongrArg fn (mkFVar fid)
          pure (← inferType prf, prf)
        let bName := Name.mkSimple s!"_vrml_bv_bit_{bIdx}"
        bIdx := bIdx + 1
        let g' ← curG.assert bName bitTy bitPrf
        let (_, g'') ← g'.intro1P
        replaceMainGoal [g'']
      let curG ← getMainGoal
      let bitSimpCtx ← curG.withContext do
        let mut st : SimpTheorems := {}
        st ← st.add (.fvar bvhiFid) #[] (mkFVar bvhiFid)
        for c in #[``BitVec.getLsbD_and, ``BitVec.getLsbD_or, ``BitVec.getLsbD_xor,
                   ``BitVec.getLsbD_not, ``BitVec.getLsbD_zero, ``BitVec.getLsbD_allOnes,
                   ``decide_true, ``Bool.true_and, ``Bool.and_true,
                   ``Bool.false_and, ``Bool.and_false, ``Bool.true_or, ``Bool.or_true,
                   ``Bool.false_or, ``Bool.or_false, ``Bool.not_true, ``Bool.not_false] do
          st ← st.addConst c
        Simp.mkContext { failIfUnchanged := false } #[st]
      let bitToSimp ← curG.withContext do
        let mut ids : Array FVarId := #[]
        for decl in ← getLCtx do
          if decl.userName.toString.startsWith "_vrml_bv_bit_" then
            ids := ids.push decl.fvarId
        return ids
      match (← simpGoal curG bitSimpCtx (simplifyTarget := true) (fvarIdsToSimp := bitToSimp)).1 with
      | none => replaceMainGoal []; return true
      | some (_, g') => replaceMainGoal [g']
      if (← getUnsolvedGoals).isEmpty then return true
      -- Collect up to 6 distinct `(BitVec.ofInt w atom).getLsbD _vrml_bvi` atoms
      -- and case-split their `Bool` values.
      let atoms ← (← getMainGoal).withContext do
        let mut roots : Array Expr := #[(← instantiateMVars (← getMainTarget)).cleanupAnnotations]
        for decl in ← getLCtx do
          if decl.userName.toString.startsWith "_vrml_bv_bit_" then
            roots := roots.push (← instantiateMVars decl.type).cleanupAnnotations
        let mut out : Array Expr := #[]
        let mut st := roots
        let mut steps : Nat := 0
        while st.size > 0 && steps < 4000 && out.size < 6 do
          steps := steps + 1
          let e := st.back!.cleanupAnnotations
          st := st.pop
          if !e.hasLooseBVars && e.isAppOfArity ``BitVec.getLsbD 3 then
            let args := e.getAppArgs
            if args[1]!.cleanupAnnotations.isAppOf ``BitVec.ofInt then
              unless out.any (· == e) do out := out.push e
              continue
          match e with
          | .app f a => st := (st.push f).push a
          | .mdata _ b => st := st.push b
          | _ => pure ()
        return out
      let boolConsts : Array Name := #[
        ``Bool.true_and, ``Bool.and_true, ``Bool.false_and, ``Bool.and_false,
        ``Bool.true_or, ``Bool.or_true, ``Bool.false_or, ``Bool.or_false,
        ``Bool.true_xor, ``Bool.xor_true, ``Bool.false_xor, ``Bool.xor_false,
        ``Bool.not_true, ``Bool.not_false, ``eq_self_iff_true,
        ``Bool.false_eq_true, ``Bool.true_eq_false]
      let reduceBitBranch (bg : MVarId) (caseFVar : FVarId) : TacticM (Option MVarId) := do
        let (ctx, toSimp) ← bg.withContext do
          let mut st : SimpTheorems := {}
          st ← st.add (.fvar caseFVar) #[] (mkFVar caseFVar)
          for c in boolConsts do
            st ← st.addConst c
          let mut ids : Array FVarId := #[]
          for decl in ← getLCtx do
            if decl.userName.toString.startsWith "_vrml_bv_bit_" then
              ids := ids.push decl.fvarId
          pure (← Simp.mkContext { failIfUnchanged := false } #[st], ids)
        match (← simpGoal bg ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
        | none => return none
        | some (_, g') =>
          -- Close immediately if any `_vrml_bv_bit_*` simplified to `False`
          let falseFid? ← g'.withContext do
            for decl in ← getLCtx do
              if decl.userName.toString.startsWith "_vrml_bv_bit_" then
                if (← instantiateMVars decl.type).cleanupAnnotations.isConstOf ``False then
                  return some decl.fvarId
            return none
          if let some ffid := falseFid? then
            let prf ← g'.withContext do mkAppM ``False.elim #[mkFVar ffid]
            g'.assign prf
            return none
          return some g'
      for atom in atoms do
        let curGoals ← getGoals
        if curGoals.isEmpty then break
        let mut nextGoals : List MVarId := []
        for sg in curGoals do
          let (disjTy, disjPrf) ← sg.withContext do
            let p := mkApp (mkConst ``Bool.eq_false_or_eq_true) atom
            pure (← inferType p, p)
          let g1 ← sg.assert `_vrml_bcase disjTy disjPrf
          let (fid, g2) ← g1.intro1
          let sgs ← g2.cases fid
          for s in sgs do
            let caseFVar? ← s.mvarId.withContext do
              -- The newly introduced `atom = false` or `atom = true` equality is the last fvar
              return s.fields.back?.bind fun e => match e with | .fvar fv => some fv | _ => none
            match caseFVar? with
            | some cfv =>
              if let some gRem ← reduceBitBranch s.mvarId cfv then
                nextGoals := nextGoals ++ [gRem]
            | none =>
              nextGoals := nextGoals ++ [s.mvarId]
        setGoals nextGoals
      if !(← getUnsolvedGoals).isEmpty then
        evalTactic (← `(tactic| all_goals first | rfl | assumption | contradiction | simp_all))
      return (← getUnsolvedGoals).isEmpty)
      (fun _ => do savedG.restore; return false)
    if !closed then
      savedG.restore
      rem := rem ++ [g]
  setGoals rem
  unless (← getUnsolvedGoals).isEmpty do
    throwError "bitvec_bitwise: goals remain"

open Lean Meta Elab Tactic in
/-- Pure kernel-checked bit-field / shift-and-mask arithmetic rung
(`bitvec_arith`): rewrites contiguous bitmask extractions (`Bits.band w x mask`
for any `mask = 2^hi - 2^lo`, covering `0xff`, `0x1ff`, `0xfff`, `0xffff`,
`0x0000_ffff_ffff_f000`, `0x0000_ffff_ffe0_0000`, `0x7fff_0000_0000_0000`),
literal right/left shifts (`shr_eq_div`, `shl_eq_mul`, `shl_eq_mul_mod`), and
disjoint bit-range OR assemblies (`bor_of_mod_pow_eq_add` /
`bor_of_lt_pow_mod_eq_add`) into linear integer arithmetic and closes via
`omega`. Zero `bv_decide`, zero custom axioms, zero Z3. -/
elab "vrml_bitvec_arith" : tactic => do
  let hasBitArith (e : Expr) : Bool :=
    e.containsConst (fun n =>
      n == ``Vermilion.Bits.band || n == ``Vermilion.Bits.bor ||
      n == ``Vermilion.Bits.shl || n == ``Vermilion.Bits.shr)
  let anyBits ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    -- Skip top-level universal quantifiers (not bit-field arithmetic goals).
    if tgt.isForall && !tgt.isArrow then return false
    if hasBitArith tgt then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if hasBitArith (← instantiateMVars decl.type) then return true
    return false
  if !anyBits then
    throwError "bitvec_arith: no bit-arithmetic operations present"
  evalTactic (← `(tactic| ((try intros); (try casesm* _ ∧ _))))
  let parseNatLit (e : Expr) : Option Nat :=
    let e := e.cleanupAnnotations
    match e.nat? with
    | some n => some n
    | none =>
      match e.getAppFnArgs with
      | (``OfNat.ofNat, #[_, nE, _]) => nE.rawNatLit?
      | _ => none
  -- Detect whether a positive integer `m` is a contiguous bitmask `2^hi - 2^lo`.
  let contiguousMask? (w : Nat) (m : Nat) : Option (Nat × Nat) :=
    if m == 0 then none
    else Id.run do
      let mut lo : Nat := 0
      let mut tmp := m
      while tmp > 0 && tmp % 2 == 0 do
        lo := lo + 1
        tmp := tmp / 2
      let mut hi := lo
      while tmp > 0 && tmp % 2 == 1 do
        hi := hi + 1
        tmp := tmp / 2
      if tmp == 0 && lo < hi && hi <= w then
        some (lo, hi)
      else
        none
  let proveArith (p : Expr) : TacticM (Option Expr) := do
    let saved ← Tactic.saveState
    tryCatchRuntimeEx (do
      let origGoals ← getGoals
      let m ← (← getMainGoal).withContext do mkFreshExprMVar p
      setGoals [m.mvarId!]
      evalTactic (← `(tactic|
        first
          | ((try simp only [Int.reducePow, Int.reduceToNat]); vrml_fast_omega)
          | (norm_num; done)
          | (norm_num; omega)))
      if (← getUnsolvedGoals).isEmpty then
        let prf ← instantiateMVars m
        setGoals origGoals
        return some prf
      else
        saved.restore
        return none)
      (fun _ => do saved.restore; return none)
  let proveInRangeW (wE : Expr) (x : Expr) : TacticM (Option (Expr × Expr)) := do
    let curG ← getMainGoal
    let direct? ← curG.withContext do
      match x.cleanupAnnotations.getAppFnArgs with
      | (``Vermilion.Bits.band, #[wA, a, b]) =>
        if wA == wE then return some (mkApp3 (mkConst ``Vermilion.Bits.band_nonneg) wA a b, mkApp3 (mkConst ``Vermilion.Bits.band_lt) wA a b) else return none
      | (``Vermilion.Bits.bor, #[wA, a, b]) =>
        if wA == wE then return some (mkApp3 (mkConst ``Vermilion.Bits.bor_nonneg) wA a b, mkApp3 (mkConst ``Vermilion.Bits.bor_lt) wA a b) else return none
      | (``Vermilion.Bits.bxor, #[wA, a, b]) =>
        if wA == wE then return some (mkApp3 (mkConst ``Vermilion.Bits.bxor_nonneg) wA a b, mkApp3 (mkConst ``Vermilion.Bits.bxor_lt) wA a b) else return none
      | (``Vermilion.Bits.shl, #[wA, a, b]) =>
        if wA == wE then return some (mkApp3 (mkConst ``Vermilion.Bits.shl_nonneg) wA a b, mkApp3 (mkConst ``Vermilion.Bits.shl_lt) wA a b) else return none
      | (``Vermilion.Bits.shr, #[wA, a, b]) =>
        if wA == wE then return some (mkApp3 (mkConst ``Vermilion.Bits.shr_nonneg) wA a b, mkApp3 (mkConst ``Vermilion.Bits.shr_lt) wA a b) else return none
      | _ => return none
    if direct?.isSome then return direct?
    let (p0, p1) ← curG.withContext do
      let zeroInt ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none]
      let twoInt ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 2), none]
      let powW ← mkAppM ``HPow.hPow #[twoInt, wE]
      pure (← mkAppM ``LE.le #[zeroInt, x], ← mkAppM ``LT.lt #[x, powW])
    let some h0 ← proveArith p0 | return none
    let some h1 ← proveArith p1 | return none
    return some (h0, h1)
  let splitCandidates : Array Nat := #[8, 12, 16, 21, 24, 30, 32, 39, 47, 48, 56]
  for _round in List.range 5 do
    if (← getUnsolvedGoals).isEmpty then return
    collapseInRangeEmods (allowOmega := true)
    if (← getUnsolvedGoals).isEmpty then return
    let bitTerms ← (← getMainGoal).withContext do
      let mut roots : Array Expr := #[(← instantiateMVars (← getMainTarget)).cleanupAnnotations]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          roots := roots.push (← instantiateMVars decl.type).cleanupAnnotations
      let mut cands : Array Expr := #[]
      let mut st := roots
      let mut steps : Nat := 0
      while st.size > 0 && steps < 8000 && cands.size < 32 do
        steps := steps + 1
        let e := st.back!.cleanupAnnotations
        st := st.pop
        if !e.hasLooseBVars then
          match e.getAppFnArgs with
          | (``Vermilion.Bits.band, #[_, _, _])
          | (``Vermilion.Bits.shr, #[_, _, _])
          | (``Vermilion.Bits.shl, #[_, _, _])
          | (``Vermilion.Bits.bor, #[_, _, _]) =>
            unless cands.any (· == e) do cands := cands.push e
          | _ => pure ()
        match e with
        | .app f a => st := (st.push f).push a
        | .letE _ t v b _ => st := ((st.push t).push v).push b
        | .mdata _ b | .proj _ _ b => st := st.push b
        | _ => pure ()
      return cands
    let mut eqProofs : Array Expr := #[]
    for term in bitTerms do
      match term.getAppFnArgs with
      | (``Vermilion.Bits.band, #[wE, x, maskE]) =>
        if let (some w, some m) := (parseNatLit wE, parseNatLit maskE) then
          if let some (lo, hi) := contiguousMask? w m then
            if let some (h0, h1) ← proveInRangeW wE x then
              let curG ← getMainGoal
              let maskEqTy ← curG.withContext do
                let twoInt ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 2), none]
                let maskRhs ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[twoInt, mkNatLit hi],
                                                   ← mkAppM ``HPow.hPow #[twoInt, mkNatLit lo]]
                mkEq maskE maskRhs
              if let some hmask ← proveArith maskEqTy then
                let prf? ← curG.withContext do
                  try
                    let hlo ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit lo, mkNatLit hi])
                    let hhi ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit hi, wE])
                    return some (← mkAppOptM ``Vermilion.Bits.band_contiguous_mask_eq
                      #[some wE, some (mkNatLit lo), some (mkNatLit hi), some x, some maskE,
                        some h0, some h1, some hlo, some hhi, some hmask])
                  catch _ => return none
                if let some p := prf? then eqProofs := eqProofs.push p
      | (``Vermilion.Bits.shr, #[wE, x, kE]) =>
        if let (some _, some _) := (parseNatLit wE, parseNatLit kE) then
          if let some (h0, h1) ← proveInRangeW wE x then
            let prf? ← (← getMainGoal).withContext do
              try return some (← mkAppOptM ``Vermilion.Bits.shr_eq_div #[some wE, some x, some kE, some h0, some h1])
              catch _ => return none
            if let some p := prf? then eqProofs := eqProofs.push p
      | (``Vermilion.Bits.shl, #[wE, x, kE]) =>
        if let (some w, some k) := (parseNatLit wE, parseNatLit kE) then
          if let some (h0, h1) ← proveInRangeW wE x then
            let curG ← getMainGoal
            let boundProp ← curG.withContext do
              let twoInt ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 2), none]
              let powK ← mkAppM ``HPow.hPow #[twoInt, ← mkAppM ``Int.toNat #[kE]]
              let powW ← mkAppM ``HPow.hPow #[twoInt, wE]
              mkAppM ``LT.lt #[← mkAppM ``HMul.hMul #[x, powK], powW]
            let prf? ← do
              if let some hb ← proveArith boundProp then
                curG.withContext do
                  try return some (← mkAppOptM ``Vermilion.Bits.shl_eq_mul #[some wE, some x, some kE, some h0, some h1, some hb])
                  catch _ => return none
              else if k <= w then
                curG.withContext do
                  try return some (← mkAppOptM ``Vermilion.Bits.shl_eq_mul_mod #[some wE, some x, some kE, some h0, some h1])
                  catch _ => return none
              else pure none
            if let some p := prf? then eqProofs := eqProofs.push p
      | (``Vermilion.Bits.bor, #[wE, a, b]) =>
        if let some w := parseNatLit wE then
          if !hasBitArith a && !hasBitArith b then
            let mut found : Option Expr := none
            for k in splitCandidates do
              if k >= w || found.isSome then continue
              let curG ← getMainGoal
              let (zeroInt, twoInt, powK, powW) ← curG.withContext do
                let z ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none]
                let t ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 2), none]
                pure (z, t, ← mkAppM ``HPow.hPow #[t, mkNatLit k], ← mkAppM ``HPow.hPow #[t, wE])
              let _ := twoInt
              -- Case 1: `a` high (multiple of 2^k), `b` low (< 2^k)
              let tryCase1 : TacticM (Option Expr) := do
                let (pA0, pAw, pAmod, pB0, pBk) ← curG.withContext do
                  pure (← mkAppM ``LE.le #[zeroInt, a],
                        ← mkAppM ``LT.lt #[a, powW],
                        ← mkEq (← mkAppM ``HMod.hMod #[a, powK]) zeroInt,
                        ← mkAppM ``LE.le #[zeroInt, b],
                        ← mkAppM ``LT.lt #[b, powK])
                let some hBk ← proveArith pBk | return none
                let some hB0 ← proveArith pB0 | return none
                let some hAmod ← proveArith pAmod | return none
                let some hA0 ← proveArith pA0 | return none
                let some hAw ← proveArith pAw | return none
                curG.withContext do
                  try
                    let hkw ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit k, wE])
                    return some (← mkAppOptM ``Vermilion.Bits.bor_of_mod_pow_eq_add
                      #[some wE, some (mkNatLit k), some a, some b,
                        some hA0, some hAw, some hAmod, some hB0, some hBk, some hkw])
                  catch _ => return none
              -- Case 2: `a` low (< 2^k), `b` high (multiple of 2^k)
              let tryCase2 : TacticM (Option Expr) := do
                let (pA0, pAk, pB0, pBw, pBmod) ← curG.withContext do
                  pure (← mkAppM ``LE.le #[zeroInt, a],
                        ← mkAppM ``LT.lt #[a, powK],
                        ← mkAppM ``LE.le #[zeroInt, b],
                        ← mkAppM ``LT.lt #[b, powW],
                        ← mkEq (← mkAppM ``HMod.hMod #[b, powK]) zeroInt)
                let some hAk ← proveArith pAk | return none
                let some hA0 ← proveArith pA0 | return none
                let some hBmod ← proveArith pBmod | return none
                let some hB0 ← proveArith pB0 | return none
                let some hBw ← proveArith pBw | return none
                curG.withContext do
                  try
                    let hkw ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit k, wE])
                    return some (← mkAppOptM ``Vermilion.Bits.bor_of_lt_pow_mod_eq_add
                      #[some wE, some (mkNatLit k), some a, some b,
                        some hA0, some hAk, some hB0, some hBw, some hBmod, some hkw])
                  catch _ => return none
              if let some p ← tryCase1 then
                found := some p
              else if let some p ← tryCase2 then
                found := some p
            if let some p := found then eqProofs := eqProofs.push p
      | _ => pure ()
    if eqProofs.isEmpty then break
    let g ← getMainGoal
    let mut st : SimpTheorems := {}
    for (p, idx) in eqProofs.zipIdx do
      st ← g.withContext do st.add (.other (Name.mkSimple s!"_vrml_bva_{idx}")) #[] p
    for c in #[``Int.ediv_one, ``Int.mul_one, ``Int.add_zero, ``Int.zero_add] do
      st ← g.withContext do st.addConst c
    let toSimp ← g.withContext do
      let mut ids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do ids := ids.push decl.fvarId
      return ids
    let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
    match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
    | none => replaceMainGoal []; return
    | some (_, g') =>
      replaceMainGoal [g']
      evalTactic (← `(tactic| try simp only [Int.reducePow, Int.reduceToNat, Int.ediv_one, Int.mul_one] at *))
  collapseInRangeEmods (allowOmega := true)
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    ((try simp only [Int.reducePow, Int.reduceToNat, Int.ediv_one, Int.mul_one] at *);
     repeat' apply And.intro;
     all_goals first | rfl | vrml_fast_omega | omega)))
  unless (← getUnsolvedGoals).isEmpty do
    throwError "bitvec_arith: goals remain"

open Lean Elab Tactic in
/-- The discharger ladder. Rungs are tried in order; the first one that
closes the goal wins and its name is reported via `trace.vrml.ladder`
(machine-consumable data for the manager/caching work: run with
`set_option trace.vrml.ladder true` or `lake env lean -Dtrace.vrml.ladder=true`).
Generated statements do not depend on the ladder's shape. -/
elab "vrml_ladder" : tactic => do
  -- Fail closed on a context too large to traverse safely: rungs like
  -- `nlinarith` recurse on the native stack (its O(n²) product generation
  -- over the hypotheses) and would SIGABRT the build (#51) — worse than a
  -- clean failure. Price the WHOLE local context (goal + every hypothesis
  -- type), not just the goal, since the blowup is driven by the hypothesis
  -- telescope (dalek-lite DL8 `mul`: ~100 hyps over deep limb terms). An
  -- over-cap goal becomes a legible interactive twin obligation.
  let mut ctxSize := exprSizeCapped (← try getMainTarget catch _ => pure default)
    vrmlGoalNodeCap
  let mut hypCount := 0
  for decl in (← getLCtx) do
    unless decl.isImplementationDetail do
      hypCount := hypCount + 1
      if ctxSize < vrmlGoalNodeCap then
        ctxSize := ctxSize + exprSizeCapped decl.type (vrmlGoalNodeCap - ctxSize)
  if ctxSize ≥ vrmlGoalNodeCap then
    throwError "vrml: goal context exceeds the automation node cap \
      ({vrmlGoalNodeCap}); left for an interactive twin proof (issue #39/#51)"
  -- `nlinarith` generates pairwise products of hypotheses (O(n²)) and
  -- recurses on the native stack over them; past ~100 hypotheses that
  -- SIGABRTs (dalek-lite DL8 `mul`: 208 hyps → ~40k products → crash,
  -- #51). Gate only the `nlinarith` rungs on `vrmlHypCap` so linear/bitwise
  -- obligations with >80 hypotheses (e.g. header parsers) still run through
  -- the linear and deterministic rungs safely.
  let skipNlinarith := hypCount ≥ vrmlHypCap
  -- Cheap, deterministic rungs come first; `smt` (cvc5 + reconstruction) is
  -- a heavy fallback placed LAST. Every rung except `smt` additionally runs
  -- under its own bounded heartbeat budget (a fresh baseline plus a cap):
  -- a rung that diverges instead of failing — e.g. `grind` e-matching
  -- quantified per-element contract hypotheses into a deep case split —
  -- hits its cap and yields, rather than burning the declaration's whole
  -- budget and starving every later rung of a goal it would have closed.
  -- `smt` stays uncapped: it is last, so there is nothing left to starve.
  -- Per-rung heartbeat budgets (user units; 0 = uncapped). The
  -- saturation rung legitimately spends more than the generic rungs:
  -- it runs a couple dozen kernel-checked `have`s before its final
  -- omega, so it gets a larger — still bounded — allowance.
  let opts ← getOptions
  let rungBudget := opts.get vermilion.rungBudget.name vermilion.rungBudget.defValue
  let saturateBudget :=
    opts.get vermilion.saturateBudget.name vermilion.saturateBudget.defValue
  let smtBudget := opts.get vermilion.smtBudget.name vermilion.smtBudget.defValue
  let smtTimeout := opts.get vermilion.smtTimeout.name vermilion.smtTimeout.defValue
  let smtTactic ←
    if smtTimeout == 0 then
      `(tactic| smt (trust := false) [*])
    else
      let seconds := Syntax.mkNumLit (toString smtTimeout)
      `(tactic| smt (trust := false) (timeout := .some $seconds) [*])
  let allRungs : List (String × Nat × Syntax.Tactic) := [
    ("grind", rungBudget, ← `(tactic| grind)),
    ("omega", rungBudget, ← `(tactic| first | vrml_fast_omega | omega)),
    -- A bit-vector goal over variables pinned to literals by equations in
    -- context (`x = 3 ⊢ Bits.band 8 x 1 = 1`, the `by (bit_vector)
    -- requires` shape): substitute them and evaluate the prelude bit
    -- operations. Deliberately NOT `decide`: kernel evaluation would also
    -- unfold hidden or opaque user spec fns and break Verus's visibility
    -- verdicts (`hide`, `#[verifier::opaque]`). Only the listed prelude
    -- definitions are unfolded.
    ("subst_bits", rungBudget, ← `(tactic| (subst_vars; vrml_eval_bits))),
    ("bitvec_bitwise", rungBudget, ← `(tactic| vrml_bitvec_bitwise)),
    ("bitvec_arith", min saturateBudget 10000, ← `(tactic| vrml_bitvec_arith)),
    ("simp_all", rungBudget, ← `(tactic| simp_all)),
    -- simp exposes linear arithmetic that omega finishes (e.g. the
    -- `ediv`/`emod` rewrites for nonzero literal divisors).
    ("simp_omega", rungBudget, ← `(tactic| (simp_all; omega))),
    -- Collection rewrites (`Seq.len_subrange`, `index_subrange`,
    -- `index_update_*`, `len_add`/`index_add_*`, …) and machine-width
    -- remainder collapses (`emod_emod_of_le`, `emod_eq_self_of_ediv_eq_zero`)
    -- are arithmetic-conditioned; running simp with an `omega` discharger
    -- across hypotheses and goal fires them cleanly before `omega` closes
    -- the residual linear goal.
    ("simp_disch_omega", rungBudget,
      ← `(tactic| vrml_simp_disch_omega)),
    -- Classical conditionals guarded by arithmetic (spec-fn `match`
    -- desugaring): try cheap targeted predicate+emod reduction first (avoids
    -- `simp_all` blowup on duplicated `match Result` terms), falling back to
    -- full `simp_all` + `omega`/`grind`.
    ("split_ifs", rungBudget,
      ← `(tactic| (
        first
          | vrml_split_ifs_fast
          | (intros
             split_ifs
             <;> simp_all
             <;> (try simp (disch := vrml_side_omega) only [
                   Vermilion.emod_emod_of_le, Vermilion.emod_eq_self_of_ediv_eq_zero] at *)
             <;> first | omega | grind)))),
    -- The same split when the conditionals live in HYPOTHESES — branch
    -- joins of `?`/`checked_*` chains arrive as nested `iteP` facts about
    -- a call result (percolator withdrawal, dalek-lite DL5). Splitting
    -- only the goal misses them; `at *` covers both. Try the fast targeted
    -- splitter first (handles large `match Result`/header structs under budget),
    -- falling back to `simp_all` + `omega`/`grind`.
    ("split_ifs_hyps", min saturateBudget 30000,
      ← `(tactic| (
        first
          | vrml_split_ifs_hyps_fast
          | (split_ifs at *
             <;> first
               | omega
               | (simp_all
                  <;> (try simp (disch := vrml_side_omega) only [
                        Vermilion.emod_emod_of_le, Vermilion.emod_eq_self_of_ediv_eq_zero] at *)
                  <;> first | omega | grind))))),
    -- Exact nat clips are conditionals. First let the public collection
    -- lemmas (`len_push`, `len_insert_new`, ...) simplify the operation; only
    -- then expose a cardinality model in the residual arithmetic branch.
    -- This ordering avoids unfolding `len` before those lemmas can match.
    ("split_clip_ifs", rungBudget, ← `(tactic| (
      split_ifs <;> intros <;> simp_all <;> try vrml_side_omega))),
    -- Contract-guard conditionals over opaque propositions (constant-time
    -- `Choice` guards and friends): classical case split, then the
    -- simp/arith finishers per branch (dalek-lite DL5).
    ("guard_split", rungBudget, ← `(tactic| vrml_guard_split)),
    -- Small-constructor datatype (`Result`/`Option`/tuple) case splitting for
    -- branch-join obligations where `simp_all` diverges on large contracts.
    ("datatype_cases", min saturateBudget 30000, ← `(tactic| vrml_datatype_cases)),
    -- Symbolic quantifier saturation for 1-var and 2-var `Int`/`Seq`
    -- quantifiers and `∃` witnesses where `grind` either lacks a trigger or
    -- diverges on pairwise index e-matching.
    ("quant_saturate", saturateBudget, ← `(tactic| vrml_quant_saturate)),
    -- Machine clips that are guarded by an `inUnsignedRange` hypothesis are
    -- identities. Ask omega only for the linear range side conditions, then
    -- leave the resulting polynomial goal to nlinarith. This is especially
    -- useful after widening casts, where VIR still emits the exact clip.
    ("clip_nlinarith", rungBudget, ← `(tactic| (
      try intros
      try casesm* _ ∧ _
      repeat' rw [Int.emod_eq_of_lt (by omega) (by omega)]
      try casesm* _ ∧ _
      repeat' apply And.intro
      all_goals nlinarith))),
    -- Nonlinear arithmetic (M4, Lean-native): products of bounded
    -- variables (overflow checks like x·N < 2⁶⁴ from x < a, N < b).
    -- The hypotheses are already in context; nlinarith gets the goal
    -- after the shared normalization.
    ("nlinarith", rungBudget, ← `(tactic| (
      -- Split conjunctive hypotheses (unfolded range facts) and goals,
      -- then close each part by nonlinear arithmetic.
      intros
      casesm* _ ∧ _
      repeat' apply And.intro
      all_goals nlinarith))),
    -- Scalar saturation (issue #35, the Aeneas `scalar_tac` counterpart):
    -- collapse update chains, instantiate bounded contract foralls,
    -- saturate pairwise product bounds, finish linear with omega. Closes
    -- the bounded-limb overflow/ensures goals of crypto arithmetic
    -- (curve25519, SymCrypt) that no single generic rung reaches.
    ("scalar_saturate",
      (if saturateBudget ≤ 200000 then min saturateBudget 30000 else saturateBudget),
      ← `(tactic| vrml_scalar_saturate)),
    -- Heavy fallback (cvc5 + kernel-checked reconstruction): last, so it is
    -- reached only for goals the deterministic rungs above cannot close.
    ("smt", smtBudget, smtTactic)
  ]
  let rungs :=
    if skipNlinarith then
      allRungs.filter fun (name, _, _) => name != "clip_nlinarith" && name != "nlinarith"
    else
      allRungs
  -- Rung hint (issue #9): the rung that closed this statement last time
  -- goes first; the rest keep their order.
  let hintsPath := opts.get vermilion.rungHints.name vermilion.rungHints.defValue
  let rungs ← if hintsPath.isEmpty then pure rungs else do
    let table ← loadRungHints hintsPath
    let hint ← match ← currentStatementHash? (← Term.getDeclName?) with
      | some hash => pure table[hash]?
      | none => pure none
    match hint with
    | some winner =>
      match rungs.find? (·.1 == winner) with
      | some rung => pure (rung :: rungs.filter (·.1 != winner))
      | none => pure rungs
    | none => pure rungs
  let goal ← try some <$> getMainGoal catch _ => pure none
  let some _ := goal | return  -- normalization already closed everything
  let mut failures : List String := []
  for (name, cap, rung) in rungs do
    -- A rung only counts when it CLOSES the goal: tactics like simp_all
    -- can succeed by mere progress, which would end the climb early with
    -- goals still open.
    let attempt := do
      if cap > 0 then
        -- Fresh heartbeat baseline + per-rung cap: the budget fields live in
        -- `Core.Context` (snapshotted from options at declaration start), so
        -- they are rebound here rather than through `withOptions`.
        let heartbeats ← IO.getNumHeartbeats
        withTheReader Core.Context (fun ctx =>
          { ctx with initHeartbeats := heartbeats,
                     maxHeartbeats := cap * 1000 }) do
          evalTactic rung
          unless (← getUnsolvedGoals).isEmpty do
            throwError "rung left goals open"
      else
        -- Uncapped (`0`) must still REBASE the heartbeat baseline: without
        -- this the rung runs in the declaration's original context, whose
        -- budget the earlier rungs have already burned, so the "uncapped"
        -- rung dies on the heartbeat limit before doing any work at all —
        -- the interactive default made the final `smt` rung a no-op while
        -- the budgeted sweeps (which take the branch above) let it run.
        -- `maxHeartbeats := 0` is core's "no limit", the documented meaning.
        let heartbeats ← IO.getNumHeartbeats
        withTheReader Core.Context (fun ctx =>
          { ctx with initHeartbeats := heartbeats, maxHeartbeats := 0 }) do
          evalTactic rung
          unless (← getUnsolvedGoals).isEmpty do
            throwError "rung left goals open"
    -- A rung hitting its heartbeat cap (or recursion depth) throws a
    -- *runtime* exception, which ordinary `try`/`catch` (and `tryTactic?`)
    -- deliberately rethrows; catch it here so it registers as that rung's
    -- failure — with the tactic state rolled back — instead of aborting
    -- the climb.
    let saved ← Tactic.saveState
    let outcome ← tryCatchRuntimeEx (tryTactic? attempt)
      fun _ => do saved.restore; pure none
    match outcome with
    | some _ =>
      trace[vrml.ladder] "discharged by {name}"
      return
    | none => failures := failures ++ [name]
  throwError "vrml: no ladder rung closed the goal (tried {failures})"

/-- Copy-and-unfold visible recursive spec-fn hypotheses one step without
destroying the original folded hypotheses (so e.g. `total = f (subrange 0 idx)`
stays intact while a copy of `f (subrange 0 (idx + 1)) ≤ MAX` unfolds once via
its defining equation). Kernel-checked `have` + `rw`; zero new axioms. -/
syntax "vrml_unfold_rec_hyps" "[" ident,* "]" : tactic
open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| vrml_unfold_rec_hyps [$ids,*]) => do
    let mut copyIdx : Nat := 0
    for idStx in ids.getElems do
      let fnName ← resolveGlobalConstNoOverload idStx
      let matchingHyps ← (← getMainGoal).withContext do
        let mut out : Array (FVarId × Expr) := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          if decl.userName.toString.startsWith "_vrml_rec_" then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          if ty.isForall && !(ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False) then
            continue
          if ty.containsConst (· == fnName) && out.size < 4 then
            out := out.push (decl.fvarId, ty)
        return out
      for (fid, ty) in matchingHyps do
        let hName := Name.mkSimple s!"_vrml_rec_{copyIdx}"
        copyIdx := copyIdx + 1
        let g ← getMainGoal
        let g' ← g.assert hName ty (mkFVar fid)
        let (_, g'') ← g'.intro1P
        replaceMainGoal [g'']
        let hIdent := mkIdent hName
        evalTactic (← `(tactic| try (rw [$idStx:ident] at $hIdent:ident; try norm_num at $hIdent:ident)))

/-- Termination helper for recursive `spec fn`s reading integer elements from
`Seq<uN>` / `Seq<iN>` / `Seq<nat>` parameters (possibly through non-recursive
visible helper specs such as `spec_u32_le` and `spec_align4`).
Flattens `And`-typed hypotheses (such as `_h_range`), selectively unfolds only
listed helpers that actually appear in the goal/hypotheses, instantiates
bounded `∀ i, (0 ≤ i ∧ i < s.len) → P (s.index i)` invariants at every
in-bounds `s.index idx` occurrence, unfolds `inUnsignedRange`/`inSignedRange`,
and closes via `omega`. Purely kernel-checked; zero new axioms. -/
syntax "vrml_decreasing_seq" "[" ident,* "]" : tactic
open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| vrml_decreasing_seq [$ids,*]) => do
    let helperNames ← ids.getElems.mapM resolveGlobalConstNoOverload
    -- Flatten conjunction hypotheses via safe `And.left`/`And.right` projections
    -- (never destructs dependent hypotheses).
    let flattenConjs : TacticM Unit := do
      let mut idx : Nat := 0
      let (initSeen, initWork) ← (← getMainGoal).withContext do
        let mut s : Array Expr := #[]
        let mut out : Array (Expr × Expr) := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          s := s.push ty
          if ty.isAppOfArity ``And 2 then
            out := out.push (ty, mkFVar decl.fvarId)
        return (s, out)
      let mut seen := initSeen
      let mut work := initWork
      let mut steps : Nat := 0
      while work.size > 0 && steps < 64 do
        steps := steps + 1
        let (ty, prf) := work.back!
        work := work.pop
        let (``And, #[a, b]) := ty.getAppFnArgs | continue
        let a := a.cleanupAnnotations
        let b := b.cleanupAnnotations
        let pa := mkApp3 (mkConst ``And.left) a b prf
        let pb := mkApp3 (mkConst ``And.right) a b prf
        for (part, pPrf) in #[(a, pa), (b, pb)] do
          if part.isAppOfArity ``And 2 then
            work := work.push (part, pPrf)
          else if !seen.any (· == part) then
            seen := seen.push part
            let g ← getMainGoal
            let hName := Name.mkSimple s!"_vrml_dec_h_{idx}"
            idx := idx + 1
            let g' ← g.assert hName part pPrf
            let (_, g'') ← g'.intro1P
            replaceMainGoal [g'']
    flattenConjs
    let mut instantiated : Array (FVarId × Expr) := #[]
    let mut instIdx : Nat := 0
    for _round in List.range 4 do
      if (← getUnsolvedGoals).isEmpty then return
      -- Unfold only listed helpers that currently appear in goal or hypotheses.
      let usedHelpers ← (← getMainGoal).withContext do
        let mut present : Array Name := #[]
        let tgt := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
        let mut exprs : Array Expr := #[tgt]
        for decl in ← getLCtx do
          unless decl.isImplementationDetail do
            exprs := exprs.push (← instantiateMVars decl.type).cleanupAnnotations
        for hName in helperNames do
          if exprs.any (fun e => e.containsConst (· == hName)) then
            present := present.push hName
        return present
      if !usedHelpers.isEmpty then
        let g ← getMainGoal
        let mut st : SimpTheorems ← g.withContext do
          let mut s : SimpTheorems := {}
          for hName in usedHelpers do
            s ← s.addDeclToUnfold hName
          return s
        let toSimp ← g.withContext do
          let mut fids : Array FVarId := #[]
          for decl in ← getLCtx do
            unless decl.isImplementationDetail do
              let ty := (← instantiateMVars decl.type).cleanupAnnotations
              if usedHelpers.any (fun hName => ty.containsConst (· == hName)) then
                fids := fids.push decl.fvarId
          return fids
        let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
        match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
        | none => replaceMainGoal []; return
        | some (_, g') => replaceMainGoal [g']
      if (← getUnsolvedGoals).isEmpty then return
      -- Collect bounded `Seq.index` quantifiers and concrete `Seq.index s idx` terms.
      let (seqQuants, seqIndices) ← (← getMainGoal).withContext do
        let mut quants : Array (FVarId × Expr) := #[]
        let mut roots : Array Expr := #[(← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations]
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          roots := roots.push ty
          if let .forallE bName bDom bBody _ := ty then
            if bDom.isConstOf ``Int then
              let matched? ← withLocalDeclD bName bDom fun i => do
                let body := (bBody.instantiate1 i).cleanupAnnotations
                if !body.isArrow then return none
                let guard := body.bindingDomain!.cleanupAnnotations
                let (``And, #[g0, g1]) := guard.getAppFnArgs | return none
                let (``LE.le, #[_, _, _, i0]) := g0.cleanupAnnotations.getAppFnArgs | return none
                let (``LT.lt, #[_, _, i1, lenE]) := g1.cleanupAnnotations.getAppFnArgs | return none
                if i0 != i || i1 != i then return none
                let (``Vermilion.Seq.len, #[_, s]) := lenE.cleanupAnnotations.getAppFnArgs | return none
                if s.containsFVar i.fvarId! then return none
                return some s
              if let some s := matched? then
                quants := quants.push (decl.fvarId, s)
        let mut indices : Array (Expr × Expr) := #[]
        let mut stack := roots
        let mut steps : Nat := 0
        while stack.size > 0 && steps < 8000 && indices.size < 48 do
          steps := steps + 1
          let e := stack.back!.cleanupAnnotations
          stack := stack.pop
          if !e.hasLooseBVars then
            match e.getAppFnArgs with
            | (``Vermilion.Seq.index, #[_, _, s, idxE]) =>
              unless indices.any (fun p => p.1 == s && p.2 == idxE) do
                indices := indices.push (s, idxE)
            | _ => pure ()
          match e with
          | .app f a => stack := (stack.push f).push a
          | .letE _ t v b _ => stack := ((stack.push t).push v).push b
          | .mdata _ b | .proj _ _ b => stack := stack.push b
          | _ => pure ()
        return (quants, indices)
      let mut addedAny := false
      for (qFid, qSeq) in seqQuants do
        for (iSeq, idxE) in seqIndices do
          if instantiated.any (fun p => p.1 == qFid && p.2 == idxE) then continue
          let eqSeq ← (← getMainGoal).withContext do
            try isDefEq qSeq iSeq catch _ => pure false
          if !eqSeq then continue
          let prf? : Option (Expr × Expr) ← do
            let saved ← Tactic.saveState
            tryCatchRuntimeEx (do
              let origGoals ← getGoals
              let curG ← getMainGoal
              let (boundsProp, resultTy, appFn) ← curG.withContext do
                let qTy := (← instantiateMVars (← qFid.getType)).cleanupAnnotations
                let .forallE _ _ bBody _ := qTy | throwError "not forall"
                let instBody := (bBody.instantiate1 idxE).cleanupAnnotations
                if !instBody.isArrow then throwError "not arrow"
                pure (instBody.bindingDomain!.cleanupAnnotations,
                      instBody.bindingBody!.cleanupAnnotations,
                      mkApp (mkFVar qFid) idxE)
              let m ← curG.withContext do mkFreshExprMVar boundsProp
              setGoals [m.mvarId!]
              let ok ← tryFastOmega
              if ok && (← getUnsolvedGoals).isEmpty then
                let prfBounds ← instantiateMVars m
                setGoals origGoals
                return some (resultTy, mkApp appFn prfBounds)
              else
                saved.restore
                return none)
              (fun _ => do saved.restore; return none)
          if let some (resTy, resPrf) := prf? then
            instantiated := instantiated.push (qFid, idxE)
            addedAny := true
            let g ← getMainGoal
            let hName := Name.mkSimple s!"_vrml_dec_elem_{instIdx}"
            instIdx := instIdx + 1
            let g' ← g.assert hName resTy resPrf
            let (_, g'') ← g'.intro1P
            replaceMainGoal [g'']
      if addedAny then
        flattenConjs
        evalTactic (← `(tactic| try simp only [Vermilion.inUnsignedRange, Vermilion.inSignedRange] at *))
        if ← tryFastOmega then return
        evalTactic (← `(tactic| try (first | omega | (simp_all [Vermilion.inUnsignedRange, Vermilion.inSignedRange]; omega))))
        if (← getUnsolvedGoals).isEmpty then return
      else if usedHelpers.isEmpty then
        break
    evalTactic (← `(tactic|
      ((try simp only [Vermilion.inUnsignedRange, Vermilion.inSignedRange] at *);
       first | omega | (simp_all [Vermilion.inUnsignedRange, Vermilion.inSignedRange, Vermilion.iteP]; split_ifs <;> omega))))

open Lean Meta Elab Tactic in
/-- Partition `vrml_norm [...]` / `vrml [...]` simp arguments into:
- `defNames`: non-recursive user spec-fn `def`s eligible for demand-driven unfolding;
- `lemmaNames`: theorem/axiom rewrite hints (e.g. vstd broadcast lemmas);
- `extraStx`: any non-plain `simpLemma` syntax (e.g. `← h`, local fvars). -/
private def partitionVrmlSimpArgs (args : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM (Array Name × Array Name × Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := do
  let env ← getEnv
  let mut defNames : Array Name := #[]
  let mut lemmaNames : Array Name := #[]
  let mut extraStx : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for stx in args do
    let raw := stx.raw
    if raw.getNumArgs == 3 && raw[0].isNone && raw[1].isNone && raw[2].isIdent then
      let resolved? ← try some <$> resolveGlobalConstNoOverload raw[2] catch _ => pure none
      match resolved? with
      | some nm =>
        match env.find? nm with
        | some (.defnInfo _) => defNames := defNames.push nm
        | _ => lemmaNames := lemmaNames.push nm
      | none => extraStx := extraStx.push stx
    else
      extraStx := extraStx.push stx
  return (defNames, lemmaNames, extraStx)

open Lean Meta Elab Tactic in
/-- Compute the capped total AST node count of a goal and all its non-detail
hypotheses. Used by `unfoldDemandDefs` so unfolding never pushes a goal past
`vrmlGoalNodeCap` into guaranteed ladder rejection. -/
private def goalCtxSizeCapped (g : MVarId) (cap : Nat) : MetaM Nat :=
  g.withContext do
    let mut total := exprSizeCapped (← instantiateMVars (← g.getType)) cap
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        if total < cap then
          total := total + exprSizeCapped (← instantiateMVars decl.type) (cap - total)
    return total

open Lean Meta Elab Tactic in
/-- Transitive bounded AST node count of a definition `nm` expanding ONLY callees
in `defSet` (capped at `limit`). Accurately identifies multi-level monolithic
specs (e.g. `spec_x86_64_walk_va` → `spec_pdpt_walk_va` → `spec_pd_walk_va` →
`spec_pt_walk_va`, or `spec_pt_loads_bind_elf`) whose individual bodies are small
but whose transitive unfolding explodes past 100k nodes. -/
private def transitiveDefSizeBounded (env : Environment) (defSet : Std.HashSet Name)
    (nm : Name) (limit : Nat := 256) : Nat := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut pending : Array Name := #[nm]
  let mut total : Nat := 0
  while !pending.isEmpty && total < limit do
    let cur := pending.back!
    pending := pending.pop
    if visited.contains cur then continue
    visited := visited.insert cur
    match env.find? cur with
    | some info =>
      match info.value? with
      | some val =>
        let mut stack : Array Expr := #[val]
        while !stack.isEmpty && total < limit do
          let e := stack.back!
          stack := stack.pop
          total := total + 1
          match e with
          | .const c _ =>
            if defSet.contains c && !visited.contains c then
              pending := pending.push c
          | .app f a => stack := (stack.push f).push a
          | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
          | .letE _ t v b _ => stack := ((stack.push t).push v).push b
          | .mdata _ b | .proj _ _ b => stack := stack.push b
          | _ => pure ()
      | none => pure ()
    | none => pure ()
  return total

open Lean Meta Elab Tactic in
/-- Demand-driven selective unfolding of `defNames`: each round inspects ONLY
the constants currently present in the goal (and, when `goalOnly := false`,
non-implementation-detail hypotheses), builds a minimal `SimpTheorems` over
only those active defs, and simplifies ONLY the target/hypotheses that
actually reference an active def. Bounded to `maxRounds` iterations, a
per-round heartbeat cap (`roundBudget` × 1000), and a context AST size cap
(`maxCtxNodes`) so no unfolding step can blow past `vrmlGoalNodeCap`.
Purely kernel-checked; zero new axioms; strictly respects Verus visibility
(never unfolds anything outside `defNames`). -/
private def unfoldDemandDefs (defNames : Array Name) (goalOnly : Bool)
    (maxRounds : Nat := 6) (roundBudget : Nat := 8000)
    (maxCtxNodes : Nat := 90000) : TacticM Unit := do
  if defNames.isEmpty then return
  let defSet : Std.HashSet Name := defNames.foldl (init := {}) fun s n => s.insert n
  for _round in List.range maxRounds do
    if (← getUnsolvedGoals).isEmpty then return
    let g ← getMainGoal
    let (activeDefs, simplifyTarget, fvarIdsToSimp) ← g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let mut active : Std.HashSet Name := {}
      let mut tgtHasDef := false
      for c in tgt.getUsedConstants do
        if defSet.contains c then
          active := active.insert c
          tgtHasDef := true
      let mut hypInfo : Array (FVarId × Array Name) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        let mut matching : Array Name := #[]
        for c in ty.getUsedConstants do
          if defSet.contains c then
            matching := matching.push c
            if !goalOnly then
              active := active.insert c
        if !matching.isEmpty then
          hypInfo := hypInfo.push (decl.fvarId, matching)
      if active.isEmpty then
        return (#[], false, #[])
      let mut toSimp : Array FVarId := #[]
      for (fid, matching) in hypInfo do
        if matching.any (active.contains ·) then
          toSimp := toSimp.push fid
      let activeArr := defNames.filter (active.contains ·)
      return (activeArr, tgtHasDef, toSimp)
    if activeDefs.isEmpty then
      break
    let savedRound ← Tactic.saveState
    let hb ← IO.getNumHeartbeats
    let roundRes ← tryCatchRuntimeEx (withoutRecover do
      withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := hb, maxHeartbeats := roundBudget * 1000 }) do
        let ctx ← g.withContext do
          let mut st : SimpTheorems := {}
          for nm in activeDefs do
            st ← st.addDeclToUnfold nm
          Simp.mkContext { failIfUnchanged := false } #[st]
        match (← simpGoal g ctx (simplifyTarget := simplifyTarget)
            (fvarIdsToSimp := fvarIdsToSimp)).1 with
        | none => return some none
        | some (_, g') => return some (some g'))
      (fun _ => do savedRound.restore; return none)
    match roundRes with
    | none =>
      -- Round hit heartbeat cap; stop unfolding with the cleanly unfolded state so far.
      break
    | some none =>
      replaceMainGoal []
      return
    | some (some g') =>
      if g' == g then
        break
      let newSize ← goalCtxSizeCapped g' maxCtxNodes
      if newSize ≥ maxCtxNodes then
        savedRound.restore
        break
      replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- Fast algebraic reduction of Rust `?` (`ControlFlow.Break`/`Continue`,
`tuple_2`, `Result`, `Option`) expressions WITHOUT unfolding any user specs.
Strictly bounded by `cap` heartbeats and context-size guard (`30000` nodes) and
only simplifies hypotheses that actually mention `ControlFlow`/`tuple_2`/
`Result`/`Option` so it can never hit `maxHeartbeats` or `maxRecDepth` on large
unfolded specs. Purely kernel-checked. -/
private def reduceTryControlFlow (cap : Nat := 2000) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  let g0 ← getMainGoal
  if (← goalCtxSizeCapped g0 30000) ≥ 30000 then return false
  let isCfConst (n : Name) : Bool :=
    match n with
    | .str _ s =>
      s == "is_Break" || s == "is_Continue" || s == "is_tuple_2" ||
      s == "get_Break__0" || s == "get_Continue__0" || s == "get_tuple_2__0" ||
      s == "get_tuple_2__1" || s == "ControlFlow" || s == "tuple_2"
    | _ => false
  let relevant ← g0.withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    if tgt.containsConst isCfConst then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).cleanupAnnotations.containsConst isCfConst then
        return true
    return false
  if !relevant then return false
  let saved ← Tactic.saveState
  let hb ← IO.getNumHeartbeats
  let res ← tryCatchRuntimeEx (withoutRecover do
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := hb, maxHeartbeats := cap * 1000 }) do
      let mut changed := false
      for _ in List.range 2 do
        if (← getUnsolvedGoals).isEmpty then return true
        let c1 ← reduceIteAccessors
        if c1 then changed := true
        if (← getUnsolvedGoals).isEmpty then return true
        let g ← getMainGoal
        let accNames ← do
          let ct ← collectConstructedTypeNames g
          collectDatatypeAccessorNames g (some ct)
        if !accNames.isEmpty then
          let isRelevantHyp (e : Expr) : Bool :=
            e.containsConst fun n =>
              isCfConst n || match n with
                | .str _ s => s == "is_Ok" || s == "is_Err" || s == "is_Some" || s == "is_None" ||
                              s == "get_Ok__0" || s == "get_Err__0" || s == "get_Some__0"
                | _ => false
          let (ctx, toSimp, simpTgt) ← g.withContext do
            let mut st : SimpTheorems := {}
            for nm in accNames do
              st ← st.addDeclToUnfold nm
            for c in #[``and_true, ``true_and, ``and_false, ``false_and,
                       ``not_true_eq_false, ``not_false_eq_true, ``imp_false,
                       ``not_not, ``false_implies, ``true_implies,
                       ``if_pos, ``if_neg, ``ite_true, ``ite_false,
                       ``dite_true, ``dite_false] do
              st ← st.addConst c
            let mut fids : Array FVarId := #[]
            for decl in ← getLCtx do
              unless decl.isImplementationDetail do
                if isRelevantHyp (← instantiateMVars decl.type).cleanupAnnotations then
                  fids := fids.push decl.fvarId
            let stgt := isRelevantHyp (← instantiateMVars (← g.getType)).cleanupAnnotations
            return (← Simp.mkContext { failIfUnchanged := false } #[st], fids, stgt)
          if simpTgt || !toSimp.isEmpty then
            match (← simpGoal g ctx (simplifyTarget := simpTgt) (fvarIdsToSimp := toSimp)).1 with
            | none => replaceMainGoal []; return true
            | some (_, g') =>
              if g' != g then
                changed := true
                replaceMainGoal [g']
        let c2 ← normalizeImpFalse
        if c2 then changed := true
        if (← getUnsolvedGoals).isEmpty then return true
        if !c1 && !c2 then break
      return changed)
    (fun _ => do saved.restore; pure false)
  return res

open Lean Meta Elab Tactic in
elab "vrml_reduce_try_cf" : tactic => do
  let _ ← reduceTryControlFlow

open Lean Meta Elab Tactic in
/-- Ultra-fast vacuous `Err` early-return closer for `Result.is_Ok ret → ...`
AND `(Result.is_Ok ret ∧ True) → ...` (the Verus `match ret { Ok(..) => .., Err(_) => true }`
postcondition lowering!) when `ret` is known to be `Err` via `?` `from_residual`
or direct `Result.Err`. Simplifies ONLY the hypotheses mentioning `ControlFlow`/
`tuple_2`/`ret` under a strict 2500-heartbeat cap so vacuous early-return
postconditions with huge 4-level walk specs close in ~2ms without splitting
`usizeMod` or unfolding a single spec. -/
private def tryCloseVacuousErrReturn : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  let rec extractIsOkArg (fuel : Nat) (e : Expr) : Option (Option FVarId) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let e := e.cleanupAnnotations
      match e.getAppFnArgs with
      | (``And, #[a, b]) =>
        match extractIsOkArg fuel a with
        | some r => some r
        | none => extractIsOkArg fuel b
      | _ =>
        if let .const (.str _ "is_Ok") _ := e.getAppFn then
          if let some arg := e.getAppArgs.back? then
            let arg := arg.cleanupAnnotations
            if arg.isFVar then some (some arg.fvarId!)
            else if arg.containsConst (fun n => match n with | .str _ "Err" => true | _ => false) then
              some none
            else none
          else none
        else none
  let targetShape? ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    if tgt.isArrow then
      match extractIsOkArg 8 tgt.bindingDomain! with
      | some fvarOpt => return some (false, fvarOpt)
      | none => return none
    else
      match tgt.getAppFnArgs with
      | (``And, #[lhs, rhs]) =>
        let lhs := lhs.cleanupAnnotations
        let rhs := rhs.cleanupAnnotations
        let rhsTrivial := rhs.isConstOf ``True ||
          (rhs.isArrow && rhs.bindingBody!.cleanupAnnotations.isConstOf ``True)
        if lhs.isArrow && rhsTrivial then
          match extractIsOkArg 8 lhs.bindingDomain! with
          | some fvarOpt => return some (true, fvarOpt)
          | none => return none
        else return none
      | _ => return none
  let some (isAndTrivial, fvarOpt) := targetShape? | return false
  -- Fast O(hyps) filter: when `ret` is an FVar, only attempt vacuous-Err closing
  -- if context actually has a direct `call_from_residual` (not under `then_`/`else_`)
  -- or `is_Err`/`Err` hypothesis mentioning `fv`. Avoids wasting any budget on
  -- live `Ok` postconditions.
  if let some fv := fvarOpt then
    let hasDirectErrEvidence ← (← getMainGoal).withContext do
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let nm := decl.userName.toString
        if nm.startsWith "then_" || nm.startsWith "else_" then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if ty.containsFVar fv then
          if nm.startsWith "call_from_residual" then return true
          if ty.containsConst (fun n => match n with | .str _ "is_Err" | .str _ "Err" => true | _ => false) then
            return true
      return false
    if !hasDirectErrEvidence then return false
  let saved ← Tactic.saveState
  let hb ← IO.getNumHeartbeats
  let ok ← tryCatchRuntimeEx (withoutRecover do
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := hb, maxHeartbeats := 5000 * 1000 }) do
      if isAndTrivial then
        evalTactic (← `(tactic| apply And.intro))
        let gs ← getGoals
        if gs.length == 2 then
          setGoals [gs[1]!]
          evalTactic (← `(tactic| ((try intro _); trivial)))
          unless (← getUnsolvedGoals).isEmpty do return false
          setGoals [gs[0]!]
        else
          return false
      -- Unfold `Vermilion.iteP` ONLY in hypotheses mentioning `ControlFlow`/`tuple_2`/`ret`
      let g0 ← getMainGoal
      let isErrRelHyp (e : Expr) : Bool :=
        (match fvarOpt with | some fv => e.containsFVar fv | none => false) ||
        e.containsConst fun n =>
          match n with
          | .str _ s => s == "is_Break" || s == "is_Continue" || s == "is_tuple_2" ||
                        s == "is_Err" || s == "ControlFlow" || s == "tuple_2"
          | _ => false
      let (iteCtx, iteFids) ← g0.withContext do
        let mut st : SimpTheorems := {}
        st ← st.addDeclToUnfold ``Vermilion.iteP
        let mut fids : Array FVarId := #[]
        for decl in ← getLCtx do
          unless decl.isImplementationDetail do
            let ty := (← instantiateMVars decl.type).cleanupAnnotations
            if ty.containsConst (· == ``Vermilion.iteP) && isErrRelHyp ty then
              fids := fids.push decl.fvarId
        return (← Simp.mkContext { failIfUnchanged := false } #[st], fids)
      if !iteFids.isEmpty then
        match (← simpGoal g0 iteCtx (simplifyTarget := false) (fvarIdsToSimp := iteFids)).1 with
        | none => replaceMainGoal []; return true
        | some (_, g') => replaceMainGoal [g']
      let _ ← reduceTryControlFlow (cap := 3000)
      if (← getUnsolvedGoals).isEmpty then return true
      let g ← getMainGoal
      let (_, g1) ← g.intro1P
      replaceMainGoal [g1]
      match fvarOpt with
      | some fv =>
        let sgs ← g1.cases fv
        for sg in sgs do
          setGoals [sg.mvarId]
          let accNames ← collectDatatypeAccessorNames sg.mvarId none
          if !accNames.isEmpty then
            let (ctx, toSimp) ← sg.mvarId.withContext do
              let mut st : SimpTheorems := {}
              for nm in accNames do
                if let .str _ s := nm then
                  if s == "is_Ok" || s == "is_Err" then
                    st ← st.addDeclToUnfold nm
              for c in #[``and_true, ``true_and, ``and_false, ``false_and,
                         ``not_true_eq_false, ``not_false_eq_true, ``imp_false,
                         ``not_not, ``false_implies, ``true_implies] do
                st ← st.addConst c
              let mut fids : Array FVarId := #[]
              for decl in ← getLCtx do
                unless decl.isImplementationDetail do
                  let ty := (← instantiateMVars decl.type).cleanupAnnotations
                  if ty.containsConst (fun n => match n with | .str _ s => s == "is_Ok" || s == "is_Err" | _ => false) then
                    fids := fids.push decl.fvarId
              return (← Simp.mkContext { failIfUnchanged := false } #[st], fids)
            match (← simpGoal sg.mvarId ctx (simplifyTarget := false) (fvarIdsToSimp := toSimp)).1 with
            | none => setGoals []; continue
            | some (_, g2) =>
              setGoals [g2]
              evalTactic (← `(tactic| (try casesm* _ ∧ _); first | contradiction | assumption))
          else
            evalTactic (← `(tactic| (try casesm* _ ∧ _); first | contradiction | assumption))
          unless (← getUnsolvedGoals).isEmpty do return false
        setGoals []
        return true
      | none =>
        -- Direct `Result.is_Ok (Result.Err _)` antecedent
        let accNames ← collectDatatypeAccessorNames g1 none
        if !accNames.isEmpty then
          let (ctx, toSimp) ← g1.withContext do
            let mut st : SimpTheorems := {}
            for nm in accNames do
              if let .str _ s := nm then
                if s == "is_Ok" || s == "is_Err" then
                  st ← st.addDeclToUnfold nm
            for c in #[``false_implies, ``not_false_eq_true] do
              st ← st.addConst c
            let mut fids : Array FVarId := #[]
            for decl in ← getLCtx do
              unless decl.isImplementationDetail do
                let ty := (← instantiateMVars decl.type).cleanupAnnotations
                if ty.containsConst (fun n => match n with | .str _ s => s == "is_Ok" || s == "is_Err" | _ => false) then
                  fids := fids.push decl.fvarId
            return (← Simp.mkContext { failIfUnchanged := false } #[st], fids)
          match (← simpGoal g1 ctx (simplifyTarget := false) (fvarIdsToSimp := toSimp)).1 with
          | none => replaceMainGoal []; return true
          | some (_, g2) =>
            replaceMainGoal [g2]
            evalTactic (← `(tactic| contradiction))
        return (← getUnsolvedGoals).isEmpty)
    (fun _ => do saved.restore; pure false)
  if !ok then saved.restore
  return ok

open Lean Meta Elab Tactic in
/-- Detect loop-exit equality `v = bound` implied by `v ≤ bound` and `¬ (v < bound)`
(or `v < bound → False`) in context, prove it via `vrml_fast_omega`, and
substitute `v` with `bound` so loop-exit invariants (`∀ k, 0 ≤ k ∧ k < i → P k`)
unify directly with postconditions (`∀ k, 0 ≤ k ∧ k < N → P k`) without unfolding. -/
private def substLoopExitEq : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  let exitPair? ← (← getMainGoal).withContext do
    let mut leBounds : Array (FVarId × Expr) := #[]
    let mut negLts : Array (FVarId × Expr) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``LE.le, #[t, _, lhs, rhs]) =>
        if t.cleanupAnnotations.isConstOf ``Int then
          if let .fvar fv := lhs.cleanupAnnotations then
            leBounds := leBounds.push (fv, rhs.cleanupAnnotations)
      | (``Not, #[inner]) =>
        match inner.cleanupAnnotations.getAppFnArgs with
        | (``LT.lt, #[t, _, lhs, rhs]) =>
          if t.cleanupAnnotations.isConstOf ``Int then
            if let .fvar fv := lhs.cleanupAnnotations then
              negLts := negLts.push (fv, rhs.cleanupAnnotations)
        | _ => pure ()
      | _ =>
        if ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False then
          match ty.bindingDomain!.cleanupAnnotations.getAppFnArgs with
          | (``LT.lt, #[t, _, lhs, rhs]) =>
            if t.cleanupAnnotations.isConstOf ``Int then
              if let .fvar fv := lhs.cleanupAnnotations then
                negLts := negLts.push (fv, rhs.cleanupAnnotations)
          | _ => pure ()
    for (fv, b1) in negLts do
      if leBounds.any (fun (fv2, b2) => fv2 == fv && b2 == b1) then
        return some (fv, b1)
    return none
  let some (fv, bound) := exitPair? | return false
  let saved ← Tactic.saveState
  let ok ← tryCatchRuntimeEx (withoutRecover do
    let g ← getMainGoal
    let eqTy ← g.withContext do mkEq (mkFVar fv) bound
    let eqMVar ← g.withContext do mkFreshExprMVar eqTy
    setGoals [eqMVar.mvarId!]
    evalTactic (← `(tactic| first | vrml_fast_omega | omega))
    if !(← getUnsolvedGoals).isEmpty then return false
    let eqPrf ← instantiateMVars eqMVar
    let g' ← g.assert `_vrml_exit_eq eqTy eqPrf
    let (eqFid, g'') ← g'.intro1
    let gSub ← Lean.Meta.subst g'' eqFid
    setGoals [gSub]
    return true)
    (fun _ => do saved.restore; pure false)
  if !ok then saved.restore
  return ok

open Lean Meta Elab Tactic in
/-- Zero-unfold backward-chaining closer against local hypotheses. Matches the
goal's head constant against universally quantified / implicative local
hypotheses under `.reducible` transparency (never unfolds user spec defs or
`BitVec`!) and discharges side conditions via `assumption`/`rfl`/`vrml_fast_omega`/`omega`. -/
private partial def abstractCloseGoal (depth : Nat := 2) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let tryCheap : TacticM Bool := do
    let savedC ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (withoutRecover do
      let ok1 ← withTransparency .reducible do
        tryTactic? (evalTactic (← `(tactic| first | assumption | rfl | trivial)))
      if ok1.isSome && (← getUnsolvedGoals).isEmpty then return true
      let ok2 ← tryTactic? (evalTactic (← `(tactic| first | vrml_fast_omega | omega)))
      return ok2.isSome && (← getUnsolvedGoals).isEmpty)
      (fun _ => do savedC.restore; pure false)
    if !ok then savedC.restore
    return ok
  if ← tryCheap then return true
  evalTactic (← `(tactic| ((try intros); (try casesm* _ ∧ _))))
  if (← getUnsolvedGoals).isEmpty then return true
  let _ ← substLoopExitEq
  if (← getUnsolvedGoals).isEmpty then return true
  if ← tryCheap then return true
  let tgt ← (← getMainGoal).withContext do
    pure (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let headMatches (e : Expr) : Bool :=
    match tgt.getAppFn, e.getAppFn with
    | .const th _, .const eh _ => th == eh
    | .fvar tf, .fvar ef => tf == ef
    | _, _ => false
  -- Step A: Try direct backward-chaining (including `∀`-quantified hyps and
  -- `Iff.mp`/`Iff.mpr`) BEFORE splitting `And`/`Iff`, so a quantified hyp whose
  -- conclusion is itself an `And` (e.g. `match walk_va(...) { Mapped(..) => .. }`)
  -- closes the goal in one step without burning heartbeats on split subgoals.
  if depth > 0 then
    let candApps ← (← getMainGoal).withContext do
      let mut cands : Array Expr := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if ty.isForall then
          let mut body := ty
          while body.isForall do
            body := body.bindingBody!.cleanupAnnotations
          if headMatches body then
            cands := cands.push (mkFVar decl.fvarId)
        else if ty.getAppFn.isConstOf ``Iff then
          let args := ty.getAppArgs
          if args.size == 2 then
            let lhs := args[0]!.cleanupAnnotations
            let rhs := args[1]!.cleanupAnnotations
            if headMatches rhs then
              if let some e ← try some <$> mkAppM ``Iff.mp #[mkFVar decl.fvarId] catch _ => pure none then
                cands := cands.push e
            if headMatches lhs then
              if let some e ← try some <$> mkAppM ``Iff.mpr #[mkFVar decl.fvarId] catch _ => pure none then
                cands := cands.push e
      return cands
    for appExpr in candApps do
      let savedH ← Tactic.saveState
      let ok ← tryCatchRuntimeEx (withoutRecover do
        let g ← getMainGoal
        let subgoals ← withTransparency .reducible do g.apply appExpr
        let mut allClosed := true
        for sg in subgoals do
          setGoals [sg]
          if !(← abstractCloseGoal (depth - 1)) then
            allClosed := false
            break
        return allClosed)
        (fun _ => pure false)
      if ok && (← getUnsolvedGoals).isEmpty then
        return true
      savedH.restore
  -- Step B: Split conjunctions (`And`) and biconditionals (`Iff`)
  if tgt.getAppFn.isConstOf ``And then
    let savedAnd ← Tactic.saveState
    evalTactic (← `(tactic| apply And.intro))
    let gs ← getGoals
    let mut allOk := true
    for g in gs do
      setGoals [g]
      if !(← abstractCloseGoal depth) then
        allOk := false
        break
    if allOk then return true
    savedAnd.restore
  if tgt.getAppFn.isConstOf ``Iff then
    let savedIff ← Tactic.saveState
    evalTactic (← `(tactic| apply Iff.intro))
    let gs ← getGoals
    let mut allOk := true
    for g in gs do
      setGoals [g]
      if !(← abstractCloseGoal depth) then
        allOk := false
        break
    if allOk then return true
    savedIff.restore
  return false

open Lean Meta Elab Tactic in
elab "vrml_abstract_close" : tactic => do
  unless (← abstractCloseGoal (depth := 2)) do
    throwError "vrml_abstract_close: goal remains"

open Lean Meta Elab Tactic in
/-- Zero-unfold loop-induction step closer:
  1. Splits `v < b + 1` into `v < b` and `v = b`, collapses in-range `emod`
     clips, fires exact-hyp Modus Ponens, and closes both branches via
     `abstractCloseGoal` without unfolding monolithic specs.
  2. Fallback: splits a linear `Int` inequality antecedent `cond` of a
     `then_*`/`else_*` conditional hypothesis (e.g. `va ≥ page_va`), fires
     `fireExactHypMP` + `collapseInRangeEmods`, and closes both branches via
     `abstractCloseGoal` (handles page-range induction steps like
     `check_r5_required_exec_translations.assert_10`). -/
elab "vrml_abstract_loop_step" : tactic => do
  evalTactic (← `(tactic| ((try intros); (try casesm* _ ∧ _))))
  if (← getUnsolvedGoals).isEmpty then return
  let _ ← substLoopExitEq
  if (← getUnsolvedGoals).isEmpty then return
  collapseInRangeEmods (allowOmega := true) (doReduceMod := false)
  if (← getUnsolvedGoals).isEmpty then return
  let stepPair? ← (← getMainGoal).withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``LT.lt, #[t, _, lhs, rhs]) =>
        if t.cleanupAnnotations.isConstOf ``Int && lhs.cleanupAnnotations.isFVar then
          match rhs.cleanupAnnotations.getAppFnArgs with
          | (``HAdd.hAdd, #[_, _, _, _, bound, kExpr]) =>
            let bound := bound.cleanupAnnotations
            if !bound.hasLooseBVars && bound.int?.isNone && kExpr.cleanupAnnotations.int? == some 1 then
              return some (lhs.cleanupAnnotations, bound)
          | _ => pure ()
      | _ => pure ()
    return none
  if let some (vExpr, bound) := stepPair? then
    let savedStep ← Tactic.saveState
    let stepOk ← tryCatchRuntimeEx (withoutRecover do
      let ltPred ← (← getMainGoal).withContext do mkAppM ``LT.lt #[vExpr, bound]
      let (gLt, gGe) ← byCasesExpr `_vrml_abs_lt ltPred
      -- Branch 1: `v < bound`
      setGoals [gLt]
      unless (← abstractCloseGoal (depth := 2)) do
        return false
      -- Branch 2: `¬ (v < bound)` -> `v = bound`
      setGoals [gGe]
      let eqTy ← gGe.withContext do mkEq vExpr bound
      let eqMVar ← gGe.withContext do mkFreshExprMVar eqTy
      setGoals [eqMVar.mvarId!]
      evalTactic (← `(tactic| first | vrml_fast_omega | omega))
      unless (← getUnsolvedGoals).isEmpty do
        return false
      let eqPrf ← instantiateMVars eqMVar
      let g' ← gGe.assert `_vrml_abs_eq eqTy eqPrf
      let (eqFid, g'') ← g'.intro1
      let gSub ← try Lean.Meta.subst g'' eqFid catch _ => pure g''
      setGoals [gSub]
      let _ ← fireExactHypMP
      let _ ← normalizeImpFalse
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      collapseInRangeEmods (allowOmega := true) (doReduceMod := false)
      let _ ← fireExactHypMP
      let _ ← normalizeImpFalse
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      return (← abstractCloseGoal (depth := 2)))
      (fun _ => pure false)
    if stepOk && (← getUnsolvedGoals).isEmpty then return
    savedStep.restore
  throwError "vrml_abstract_loop_step: goals remain"

open Lean Meta Elab Tactic in
/-- Fail-fast multi-goal `vrml_ladder`: runs `vrml_ladder` on each remaining
goal sequentially and stops immediately on the first failing goal (avoids
burning 2x ladder budget on both 32-bit and 64-bit `usizeMod` subgoals when
the first subgoal already fails). -/
private def runLadderFailFast : TacticM Unit := do
  let gs ← getGoals
  for g in gs do
    setGoals [g]
    evalTactic (← `(tactic| vrml_ladder))
  setGoals []

open Lean Meta Elab Tactic in
/-- Apply any broadcast lemma hints, non-plain simp arguments, prelude range/clip
normalization, and symbolic `usize` splitting after demand-driven spec unfolding. -/
private def finishVrmlNorm (lemmaNames : Array Name)
    (extraStx : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  if !lemmaNames.isEmpty then
    let g ← getMainGoal
    let (ctx, toSimp) ← g.withContext do
      let mut st : SimpTheorems := {}
      for nm in lemmaNames do
        st ← st.addConst nm
      let mut fids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          fids := fids.push decl.fvarId
      return (← Simp.mkContext { failIfUnchanged := false } #[st], fids)
    match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
    | none => replaceMainGoal []; return
    | some (_, g') => replaceMainGoal [g']
  if !extraStx.isEmpty then
    evalTactic (← `(tactic| try simp only [$extraStx,*] at *))
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    ((try simp only [Vermilion.inUnsignedRange, Vermilion.inSignedRange,
      Vermilion.natClip, Vermilion.sclip, Vermilion.iteP,
      Int.reducePow, Nat.reducePow] at *); try vrml_usize_facts)))

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| vrml_norm [$ids,*]) => do
    if (← getUnsolvedGoals).isEmpty then return
    evalTactic (← `(tactic| try vrml_reduce_dite_pre))
    if (← getUnsolvedGoals).isEmpty then return
    let (defNames, lemmaNames, extraStx) ← partitionVrmlSimpArgs ids.getElems
    unfoldDemandDefs defNames (goalOnly := false) (maxRounds := 8)
    finishVrmlNorm lemmaNames extraStx

open Lean Meta Elab Tactic in
/-- Try closing all remaining goals with a single tactic under a bounded
heartbeat budget, rolling back state on failure or resource exhaustion. -/
private def tryCloseAllBounded (cap : Nat) (tac : Syntax.Tactic) : TacticM Bool := do
  let saved ← Tactic.saveState
  let heartbeats ← IO.getNumHeartbeats
  let attempt : TacticM Bool := withoutRecover do
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := heartbeats, maxHeartbeats := cap * 1000 }) do
      evalTactic tac
      unless (← getUnsolvedGoals).isEmpty do
        throwError "tryCloseAllBounded: goals remain"
    pure true
  tryCatchRuntimeEx attempt fun _ => do
    saved.restore
    pure false

/-- Default automation hook: normalize, then climb the ladder on every
remaining goal. -/
macro "vrml" : tactic =>
  `(tactic| (vrml_norm; all_goals vrml_ladder))

/-- `vrml [f, g, …]` additionally unfolds the listed definitions during
normalization — the per-obligation visibility hook of the no-fuel
spec-function design (a revealed function's name is listed; a hidden one
is not). Uses 3-stage demand-driven escalation:
  0. Zero-unfold fast path (prelude only + cheap `omega`/`grind`),
  1. Goal-demand selective unfolding (only specs appearing in the goal,
     when hypotheses contain other unrelated specs),
  2. Full demand-driven unfolding + full `vrml_ladder` under a fresh
     heartbeat baseline. -/
syntax "vrml" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| vrml [$ids,*]) => do
    if (← getUnsolvedGoals).isEmpty then return
    -- Pre-Stage-0 fast checks (O(1), before `vrml_norm` / `vrml_usize_facts` splits):
    -- 1. Direct hypothesis match / trivial `True` / syntactic `rfl` under
    -- `.reducible` transparency (never unfolds `BitVec` or user spec defs!).
    let preOk ← do
      let savedPre ← Tactic.saveState
      let ok ← tryCatchRuntimeEx (withoutRecover do
        withTransparency .reducible do
          evalTactic (← `(tactic| ((try intros); first | assumption | rfl | trivial)))
          return (← getUnsolvedGoals).isEmpty)
        (fun _ => pure false)
      if !ok then savedPre.restore
      pure ok
    if preOk && (← getUnsolvedGoals).isEmpty then
      return
    -- 2. Vacuous `Result.is_Ok ret → ...` early-return postconditions (`?` or `Err`)
    if ← tryCloseVacuousErrReturn then
      return
    let (defNames, lemmaNames, extraStx) ← partitionVrmlSimpArgs ids.getElems
    let env ← getEnv
    let defSet : Std.HashSet Name := defNames.foldl (init := {}) fun s n => s.insert n
    let smallThreshold : Nat := 250
    let smallDefs := defNames.filter fun nm =>
      transitiveDefSizeBounded env defSet nm (smallThreshold + 1) ≤ smallThreshold
    let (hasAnyDef, hasLargeDef, hasLargeGoalDef, hasQuantOrChoose, hasSmallEnum) ← (← getMainGoal).withContext do
      let smallSet : Std.HashSet Name := smallDefs.foldl (init := {}) fun s n => s.insert n
      let tgt := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
      let mut anyDef := false
      let mut largeAny := false
      let mut largeGoal := false
      let mut quantOrChoose := (tgt.isForall && !tgt.isArrow) ||
        tgt.containsConst (fun n => n == ``Exists || n == ``Vermilion.chooseSpec)
      let mut smallEnum := false
      let isEnumConst (n : Name) : Bool :=
        match n with
        | .str _ s => s == "is_Ok" || s == "is_Err" || s == "is_Some" || s == "is_None" ||
                      s == "is_Break" || s == "is_Continue" || s == "is_Unmapped" || s == "is_Fault"
        | _ => false
      if tgt.containsConst isEnumConst then smallEnum := true
      for c in tgt.getUsedConstants do
        if defSet.contains c then
          anyDef := true
          if !smallSet.contains c then
            largeAny := true
            largeGoal := true
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if !quantOrChoose && ((ty.isForall && !ty.isArrow) ||
            ty.containsConst (fun n => n == ``Exists || n == ``Vermilion.chooseSpec)) then
          quantOrChoose := true
        if !smallEnum && ty.containsConst isEnumConst then
          smallEnum := true
        for c in ty.getUsedConstants do
          if defSet.contains c then
            anyDef := true
            if !smallSet.contains c then
              largeAny := true
      return (anyDef, largeAny, largeGoal, quantOrChoose, smallEnum)
    let opts ← getOptions
    let rungBudget := opts.get vermilion.rungBudget.name vermilion.rungBudget.defValue
    if hasAnyDef then
      -- Stage 0 (Fuel 0): Zero-unfold compositional fast path (prelude + `?` CF
      -- reduction + backward-chaining + omega/grind + optional datatype/loop-step).
      let saved0 ← Tactic.saveState
      let stage0Ok ← do
        let cap0 := min rungBudget 1200
        let heartbeats ← IO.getNumHeartbeats
        tryCatchRuntimeEx (withoutRecover do
          withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := heartbeats, maxHeartbeats := (cap0 * 8) * 1000 }) do
            evalTactic (← `(tactic| vrml_norm))
            if (← getUnsolvedGoals).isEmpty then return true
            evalTactic (← `(tactic| all_goals vrml_reduce_try_cf))
            if (← getUnsolvedGoals).isEmpty then return true
            if ← tryCloseAllBounded (min rungBudget 2000) (← `(tactic| all_goals vrml_abstract_close)) then
              return true
            if ← tryCloseAllBounded cap0 (← `(tactic| all_goals (first | vrml_fast_omega | omega))) then
              return true
            if ← tryCloseAllBounded cap0 (← `(tactic| all_goals grind)) then
              return true
            if hasSmallEnum then
              if ← tryCloseAllBounded (min rungBudget 2000) (← `(tactic| all_goals vrml_datatype_cases)) then
                return true
            if hasQuantOrChoose then
              if ← tryCloseAllBounded (min rungBudget 3500) (← `(tactic| all_goals vrml_abstract_loop_step)) then
                return true
              if hasLargeDef then
                if ← tryCloseAllBounded (min rungBudget 3500) (← `(tactic| all_goals vrml_quant_saturate)) then
                  return true
            return false)
          (fun _ => pure false)
      if stage0Ok && (← getUnsolvedGoals).isEmpty then
        return
      saved0.restore
      -- Stage 1 (Small-spec demand unfolding): ONLY when a transitively-large/
      -- monolithic spec is present, unfold transitively-small specs (≤ 250 AST
      -- nodes) while keeping monolithic specs (4-level walks, ELF bindings) folded.
      if hasLargeDef && !smallDefs.isEmpty then
        let saved1 ← Tactic.saveState
        let cap1 := min rungBudget 1500
        let stage1Ok ← tryCatchRuntimeEx (withoutRecover do
          let heartbeats ← IO.getNumHeartbeats
          withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := heartbeats, maxHeartbeats := (cap1 * 6) * 1000 }) do
            evalTactic (← `(tactic| try vrml_reduce_dite_pre))
            unfoldDemandDefs smallDefs (goalOnly := false) (maxRounds := 3) (roundBudget := 4000) (maxCtxNodes := 60000)
            finishVrmlNorm lemmaNames extraStx
            if (← getUnsolvedGoals).isEmpty then return true
            evalTactic (← `(tactic| all_goals vrml_reduce_try_cf))
            if (← getUnsolvedGoals).isEmpty then return true
            for tac in #[
              ← `(tactic| all_goals vrml_abstract_close),
              ← `(tactic| all_goals (first | vrml_fast_omega | omega)),
              ← `(tactic| all_goals grind),
              ← `(tactic| all_goals simp_all),
              ← `(tactic| all_goals vrml_simp_disch_omega),
              ← `(tactic| all_goals vrml_datatype_cases)
            ] do
              if ← tryCloseAllBounded cap1 tac then
                return true
            if hasQuantOrChoose then
              if ← tryCloseAllBounded (min rungBudget 3000) (← `(tactic| all_goals vrml_quant_saturate)) then
                return true
            return false)
          (fun _ => pure false)
        if stage1Ok && (← getUnsolvedGoals).isEmpty then
          return
        saved1.restore
      -- Stage 2 (Fuel-1/2 goal-only unfolding): ONLY when the goal mentions a large
      -- spec, unfold goal specs by 1 step (and optionally 1 more step for 2-level
      -- wrappers like `spec_valid_static_pvh_boot_layout -> spec_va_in_layout_exec`)
      -- while keeping compositional callee `ensures` folded and matchable.
      if hasLargeGoalDef then
        let saved2 ← Tactic.saveState
        let cap2 := min rungBudget 2000
        let stage2Ok ← tryCatchRuntimeEx (withoutRecover do
          let heartbeats ← IO.getNumHeartbeats
          withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := heartbeats, maxHeartbeats := (cap2 * 6) * 1000 }) do
            evalTactic (← `(tactic| try vrml_reduce_dite_pre))
            unfoldDemandDefs defNames (goalOnly := true) (maxRounds := 1) (roundBudget := 4000) (maxCtxNodes := 60000)
            finishVrmlNorm lemmaNames extraStx
            if (← getUnsolvedGoals).isEmpty then return true
            evalTactic (← `(tactic| all_goals vrml_reduce_try_cf))
            if (← getUnsolvedGoals).isEmpty then return true
            for tac in #[
              ← `(tactic| all_goals vrml_abstract_close),
              ← `(tactic| all_goals (first | vrml_fast_omega | omega)),
              ← `(tactic| all_goals grind),
              ← `(tactic| all_goals simp_all),
              ← `(tactic| all_goals vrml_datatype_cases)
            ] do
              if ← tryCloseAllBounded cap2 tac then
                return true
            if hasQuantOrChoose then
              if ← tryCloseAllBounded cap2 (← `(tactic| all_goals vrml_quant_saturate)) then
                return true
            -- Fuel-2 goal-only step for 2-level compositional wrappers
            unfoldDemandDefs defNames (goalOnly := true) (maxRounds := 1) (roundBudget := 4000) (maxCtxNodes := 60000)
            if (← getUnsolvedGoals).isEmpty then return true
            if ← tryCloseAllBounded cap2 (← `(tactic| all_goals vrml_abstract_close)) then
              return true
            if ← tryCloseAllBounded cap2 (← `(tactic| all_goals grind)) then
              return true
            return false)
          (fun _ => pure false)
        if stage2Ok && (← getUnsolvedGoals).isEmpty then
          return
        saved2.restore
    -- Stage 3: Full bounded demand-driven unfolding + fail-fast full ladder under
    -- a fresh heartbeat baseline so Stages 0-2 can never starve Stage 3.
    -- Deliberately does NOT mutate the goal via `vrml_reduce_try_cf` before
    -- `vrml_ladder` so Stage 3 preserves 100% exact `c281608` compatibility.
    let heartbeats ← IO.getNumHeartbeats
    withTheReader Core.Context (fun ctx => { ctx with initHeartbeats := heartbeats }) do
      evalTactic (← `(tactic| try vrml_reduce_dite_pre))
      unfoldDemandDefs defNames (goalOnly := false) (maxRounds := 6) (roundBudget := max (rungBudget * 2) 8000) (maxCtxNodes := 90000)
      finishVrmlNorm lemmaNames extraStx
      if (← getUnsolvedGoals).isEmpty then return
      runLadderFailFast

/-- `vrml_first | t₁ | t₂ | …` tries the alternatives in order; the first
that closes the goal wins. Unlike core `first`, each alternative runs
against a fresh heartbeat baseline (under the declaration's own budget),
and running out of heartbeats or recursion depth counts as that
alternative's failure. A heavy failed attempt therefore cannot starve the
next one: the rule the ladder applies to its rungs, one level up. Emitted
for obligations that unfold recursive spec fns, where the alternatives are
unfolding depths (see `renderObligation`). The last alternative's error is
the one reported. -/
syntax (name := vrmlFirst) "vrml_first "
  withPosition((ppDedent(ppLine) colGe "| " tacticSeq)+) : tactic

open Lean Elab Tactic in
@[tactic vrmlFirst] def evalVrmlFirst : Tactic := fun stx => do
  let alts := stx[1].getArgs.map (·[1])
  if alts.isEmpty then throwError "vrml_first: no alternatives"
  -- Close vacuous `Err` early-return postconditions before spending recursive
  -- spec unfolding rounds on `scan_pt_note_stream` / `find_unique_*`.
  if ← tryCloseVacuousErrReturn then return
  -- Like core `first`: every alternative but the last runs without error
  -- recovery, so its failure is a real exception rather than a logged
  -- error plus an abort (which rolling back the state would silence). The
  -- last runs normally, so its error is the one reported.
  for alt in alts.pop do
    let saved ← Tactic.saveState
    let heartbeats ← IO.getNumHeartbeats
    let attempt : TacticM Bool := withoutRecover do
      withTheReader Core.Context (fun ctx => { ctx with initHeartbeats := heartbeats }) do
        evalTactic alt
        unless (← getUnsolvedGoals).isEmpty do
          throwError "vrml_first: alternative left goals open"
      pure true
    let closed ← tryCatchRuntimeEx attempt fun _ => do
      saved.restore
      pure false
    if closed then return
  let heartbeats ← IO.getNumHeartbeats
  withTheReader Core.Context (fun ctx => { ctx with initHeartbeats := heartbeats }) do
    evalTactic alts.back!

open Lean Elab Command in
/-- Audit every `@[vrml_obligation]` / `@[vrml_evidence]` declaration of the
current module: each must depend on no axiom beyond Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`). This rejects `sorry` and
`admit` (`sorryAx`), `native_decide` (per-declaration compiler-trust
axioms), and any user-declared `axiom` reached through helper lemmas.
`vrml_check --twin-check` appends this command to the twin it checks, so a
twin that merely *compiles* is not accepted as a proof (issue #1). Silent
on success. -/
elab "#vrml_audit" : command => do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let local_ := env.checked.get.constants.foldStage2 (fun names name _ => names.push name) #[]
  let mut problems : Array MessageData := #[]
  for name in local_ do
    if vermilionObligationAttr.hasTag env name || vermilionEvidenceAttr.hasTag env name then
      let axioms ← collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        problems := problems.push m!"`{name}` depends on {extra.toList}"
  unless problems.isEmpty do
    throwError m!"vrml audit: {problems.size} obligation(s) are not proved from \
      Lean's standard axioms alone (a `sorry`/`admit`, a user `axiom`, or \
      `native_decide`):{indentD (MessageData.joinSep problems.toList Format.line)}"

open Lean Meta Elab Command Tactic in
/-- Vacuity probe (issue #16): for every `@[vrml_obligation]` of the current
module, try to prove `False` from its hypotheses alone (the goal replaced by
`False`) with cheap, bounded tactics. Each success is reported as an
information message `vrml vacuity: <name> <statement hash>`: the obligation
holds whatever its goal says. That is legitimate for dead code (a branch
that contradicts `requires`, code after `assert(false)`) and a lowering bug
otherwise; `vrml_check --vacuity` lists them against an allowlist. Proof
bodies are irrelevant here, only the theorem types are read. -/
elab "#vrml_vacuity" : command => do
  let env ← getEnv
  let local_ := env.checked.get.constants.foldStage2 (fun names name _ => names.push name) #[]
  let names := (local_.filter (vermilionObligationAttr.hasTag env ·)).qsort
    (fun a b => a.toString < b.toString)
  for name in names do
    let some info := env.find? name | continue
    let vacuous ← liftTermElabM do
      let probe ← forallTelescope info.type fun xs _ =>
        mkForallFVars xs (mkConst ``False)
      let goal ← mkFreshExprMVar probe
      let heartbeats ← IO.getNumHeartbeats
      -- `tryCatchRuntimeEx`: running out of the probe's heartbeat budget is a
      -- runtime exception, which a plain `try … catch` does not intercept.
      -- A probe that times out simply did not find a contradiction.
      tryCatchRuntimeEx
        (withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := heartbeats, maxHeartbeats := 40000 * 1000 }) do
          let remaining ← Term.withoutErrToSorry <| Tactic.run goal.mvarId! do
            evalTactic (← `(tactic|
              (intros; vrml_norm; first | omega | (simp_all; done) | grind)))
          pure remaining.isEmpty)
        (fun _ => pure false)
    if vacuous then
      let hash := (← liftTermElabM (currentStatementHash? (some name))).getD "?"
      logInfo m!"vrml vacuity: {name} {hash}"

end Vermilion
