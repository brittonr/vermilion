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

/-- Normalization shared by every discharger rung. -/
macro "vrml_norm" : tactic =>
  `(tactic|
    ((try simp only [Vermilion.inUnsignedRange, Vermilion.inSignedRange,
      Vermilion.natClip, Vermilion.sclip, Vermilion.iteP,
      Int.reducePow, Nat.reducePow] at *); try vrml_usize_facts))

/-- `vrml_norm` extended with extra simp arguments (the revealed spec-fn
definitions and broadcast hints of `vrml [ids]`). Both entry points share
this one normalization list, so an obligation's goal shape no longer
depends on whether its file defines a spec fn (issue #8). -/
syntax "vrml_norm" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| vrml_norm [$ids,*]) =>
    `(tactic|
      ((try simp only [Vermilion.inUnsignedRange, Vermilion.inSignedRange,
        Vermilion.natClip, Vermilion.sclip, Vermilion.iteP,
        Int.reducePow, Nat.reducePow, $ids,*] at *); try vrml_usize_facts))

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

open Lean Meta Elab Tactic in
/-- Collapse in-range `a % m` (and `Vermilion.emod a m`) clips across hypotheses
and goal in O(unique terms) time:
1. Reduces literal `%` via `Int.reduceMod`.
2. Direct-hypothesis O(1) fast path: extracts `(0 ≤ e)` and `(e < k)` / `(e ≤ k)`
   from context (walking through `And`s) and immediately synthesizes
   `Int.emod_eq_of_lt` proofs for any `e % m` with `k ≤ m` — ZERO `omega` calls!
3. Deduplicated bounded `omega` fallback (at most 6 unique non-`Seq.index` terms)
   when `allowOmega = true`.
Runs up to 2 passes so nested clips (e.g. `((x % 2^64) * 56) % 2^64`) collapse
completely without starving tight heartbeat budgets. -/
private def collapseInRangeEmods (allowOmega : Bool := true) (doReduceMod : Bool := true) : TacticM Unit := do
  if doReduceMod then
    evalTactic (← `(tactic| try simp only [Int.reduceMod] at *))
    if (← getUnsolvedGoals).isEmpty then return
  for _ in List.range 4 do
    if (← getUnsolvedGoals).isEmpty then return
    let g ← getMainGoal
    let (eqProofs, changed) ← g.withContext do
      -- 1. Collect direct `0 ≤ e` and `e < bound` / `e ≤ bound` proofs (splitting `And`s)
      let mut loBounds : Array (Expr × Expr) := #[]
      let mut hiBounds : Array (Expr × Bool × Int × Expr × Expr) := #[] -- (e, isLe, boundVal, boundExpr, prf)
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
              unless hiBounds.any (fun x => x.1 == e && (if x.2.1 then x.2.2.1 + 1 else x.2.2.1) ≤ strictBound) do
                hiBounds := hiBounds.push (e, true, kv, rhs.cleanupAnnotations, prf)
        | (``LT.lt, #[t, _, lhs, rhs]) =>
          if t.cleanupAnnotations.isConstOf ``Int then
            if lhs.cleanupAnnotations.int? == some 0 then
              let e := rhs.cleanupAnnotations
              let lePrf ← mkAppM ``Int.le_of_lt #[prf]
              unless loBounds.any (·.1 == e) do loBounds := loBounds.push (e, lePrf)
            else if let some kv := rhs.cleanupAnnotations.int? then
              let e := lhs.cleanupAnnotations
              unless hiBounds.any (fun x => x.1 == e && (if x.2.1 then x.2.2.1 + 1 else x.2.2.1) ≤ kv) do
                hiBounds := hiBounds.push (e, false, kv, rhs.cleanupAnnotations, prf)
        | _ => pure ()
      -- 2. Scan goal + context for unique `(isVrml, lhs, m, mv)` mod terms
      let mut roots : Array Expr := #[(← instantiateMVars (← g.getType)).cleanupAnnotations]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          roots := roots.push (← instantiateMVars decl.type).cleanupAnnotations
      let mut modTerms : Array (Bool × Expr × Expr × Int) := #[]
      let mut stack := roots
      let mut steps : Nat := 0
      while stack.size > 0 && steps < 40000 do
        steps := steps + 1
        let e := stack.back!.cleanupAnnotations
        stack := stack.pop
        match e.getAppFnArgs with
        | (``HMod.hMod, #[t1, t2, t3, _, lhs, m]) =>
          if t1.cleanupAnnotations.isConstOf ``Int && t2.cleanupAnnotations.isConstOf ``Int &&
             t3.cleanupAnnotations.isConstOf ``Int then
            let lhs := lhs.cleanupAnnotations
            let m := m.cleanupAnnotations
            if !lhs.hasLooseBVars && lhs.int?.isNone then
              if let some mv := m.int? then
                if mv > 0 then
                  unless modTerms.any (fun x => !x.1 && x.2.1 == lhs && x.2.2.2 == mv) do
                    modTerms := modTerms.push (false, lhs, m, mv)
        | (``Vermilion.emod, #[lhs, m]) =>
          let lhs := lhs.cleanupAnnotations
          let m := m.cleanupAnnotations
          if !lhs.hasLooseBVars && lhs.int?.isNone then
            if let some mv := m.int? then
              if mv > 0 then
                unless modTerms.any (fun x => x.1 && x.2.1 == lhs && x.2.2.2 == mv) do
                  modTerms := modTerms.push (true, lhs, m, mv)
        | _ => pure ()
        match e with
        | .app f a => stack := (stack.push f).push a
        | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
        | .letE _ t v b _ => stack := ((stack.push t).push v).push b
        | .mdata _ b | .proj _ _ b => stack := stack.push b
        | _ => pure ()
      -- 3. Prove `lhs % m = lhs` (or `Vermilion.emod lhs m = lhs`) for each unique term
      let mut proofs : Array Expr := #[]
      let mut omegaBudget : Nat := 6
      for (isVrml, lhs, m, mv) in modTerms do
        let mut hLo? : Option Expr := (loBounds.find? (·.1 == lhs)).map (·.2)
        let mut hLt? : Option Expr := none
        if let some (_, isLe, bv, bExpr, hHi) := hiBounds.find? (fun x =>
            x.1 == lhs && (if x.2.1 then x.2.2.1 < mv else x.2.2.1 ≤ mv)) then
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
        let mut eqPrf? : Option Expr := none
        if let (some hLo, some hLt) := (hLo?, hLt?) then
          try
            let modEq ← mkAppM ``Int.emod_eq_of_lt #[hLo, hLt]
            if isVrml then
              let neZero ← mkDecideProof (← mkAppM ``Ne #[m, mkIntLit 0])
              let vrmlEq ← mkAppM ``Vermilion.emod_of_ne_zero #[lhs, neZero]
              eqPrf? := some (← mkEqTrans vrmlEq modEq)
            else
              eqPrf? := some modEq
          catch _ => pure ()
        else if allowOmega && omegaBudget > 0 && !lhs.isAppOf ``Vermilion.Seq.index then
          omegaBudget := omegaBudget - 1
          let saved ← Tactic.saveState
          let res ← tryCatchRuntimeEx (do
            let zeroE := mkIntLit 0
            let leTy ← mkAppM ``LE.le #[zeroE, lhs]
            let ltTy ← mkAppM ``LT.lt #[lhs, m]
            let conjTy := mkAnd leTy ltTy
            let mvar ← mkFreshExprMVar conjTy
            setGoals [mvar.mvarId!]
            let ok ← tryTactic? (evalTactic (← `(tactic| omega)))
            if ok.isSome && (← getUnsolvedGoals).isEmpty then
              let prf ← instantiateMVars mvar
              setGoals [g]
              let hLo := mkApp3 (mkConst ``And.left) leTy ltTy prf
              let hLt := mkApp3 (mkConst ``And.right) leTy ltTy prf
              let modEq ← mkAppM ``Int.emod_eq_of_lt #[hLo, hLt]
              if isVrml then
                let neZero ← mkDecideProof (← mkAppM ``Ne #[m, mkIntLit 0])
                let vrmlEq ← mkAppM ``Vermilion.emod_of_ne_zero #[lhs, neZero]
                return some (← mkEqTrans vrmlEq modEq)
              else
                return some modEq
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
  -- Collapse direct-hypothesis in-range `%` clips BEFORE `split_ifs` so
  -- conditions like `(a + ((b % 2^64 * 56 % 2^64) % 2^64)) > 2^64 - 1`
  -- canonicalize identically across hypotheses and target.
  collapseInRangeEmods (allowOmega := false)
  if (← getUnsolvedGoals).isEmpty then return
  if splitHyps then
    evalTactic (← `(tactic| split_ifs at *))
  else
    evalTactic (← `(tactic| split_ifs))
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
    let isPredHyps ← (← getMainGoal).withContext do
      let mut out : Array FVarId := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        let isPredApp (e : Expr) : Bool :=
          match e.cleanupAnnotations.getAppFn with
          | .const (.str _ s) _ => s.startsWith "is_"
          | _ => false
        if isPredApp ty then
          out := out.push decl.fvarId
        else match ty.getAppFnArgs with
          | (``Not, #[inner]) => if isPredApp inner then out := out.push decl.fvarId
          | _ => pure ()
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
    let mut targets : Array FVarId := #[]
    -- Priority 1: 2-constructor scrutinees used in hypotheses and NOT pinned by `v = rhs`
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      if eqLhsVars.contains decl.fvarId then continue
      unless usedInHypPred.contains decl.fvarId do continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let .const indName _ := ty.getAppFn then
        if let some (.inductInfo ind) := env.find? indName then
          if ind.ctors.length == 2 && targets.size < 3 then
            targets := targets.push decl.fvarId
    -- Priority 2: fallback to any remaining 2-constructor scrutinee
    if targets.isEmpty then
      for decl in ← getLCtx do
        if decl.isImplementationDetail || decl.isLet then continue
        unless usedInHypPred.contains decl.fvarId || usedInGoalPred.contains decl.fvarId do continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if let .const indName _ := ty.getAppFn then
          if let some (.inductInfo ind) := env.find? indName then
            if ind.ctors.length == 2 && targets.size < 3 then
              targets := targets.push decl.fvarId
    return targets
  if splitFVars.isEmpty then
    throwError "datatype_cases: no 2-constructor datatype scrutinees to split"
  -- Precompute `is_*`/`get_*` simp lemmas ONLY for the datatypes we actually
  -- split (and constructed types), avoiding touching unrelated struct
  -- projections (e.g. 8-field geometry structs) on every branch.
  let splitTypeNames ← (← getMainGoal).withContext do
    let mut out : Array Name ← collectConstructedTypeNames (← getMainGoal)
    for fid in splitFVars do
      let decl ← fid.getDecl
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let .const indName _ := ty.getAppFn then
        unless out.contains indName do out := out.push indName
    return out
  let accNames ← collectDatatypeAccessorNames (← getMainGoal) (some splitTypeNames)
  -- Prebuild `Simp.Context` ONCE for all split branches (avoids re-elaborating
  -- `simp only [$accSep,*]` on every branch).
  let pruneCtx ← (← getMainGoal).withContext do
    let mut st : SimpTheorems ← addAccessorLemmas {} accNames
    for c in #[``and_true, ``true_and, ``and_false, ``false_and,
               ``not_true_eq_false, ``not_false_eq_true,
               ``false_implies, ``true_implies, ``not_not, ``forall_const,
               ``iff_true, ``true_iff, ``iff_false, ``false_iff, ``iff_self] do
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
/-- Symbolic quantifier-instantiation rung (`quant_saturate`): instantiates
universal `Int` quantifiers (1-var unguarded, 1-var guarded, 2-var adjacent
`j = i + 1`, and 2-var general pairs) at occurring symbolic `Seq.index`
indices and `Int` local variables, discharging guards via `omega` with every
instantiated fact kernel-checked on the spot. Also handles `∃ i : Int`
hypotheses (unpack) and `∃ i : Int` goals (candidate witnesses). -/
elab "vrml_quant_saturate" : tactic => do
  -- Reduce constructor-applied `is_*`/`get_*` predicates (e.g. `is_Ok (Err _)`)
  -- before normalizing `False ↔ P` / `P ↔ False` / `∀` / `→` / `∧`, so
  -- negated-spec postconditions (`is_Ok (Err _) ↔ spec_valid s`) immediately
  -- introduce `spec_valid s` into the hypothesis context.
  let ctorTypes ← collectConstructedTypeNames (← getMainGoal)
  let accNames ← collectDatatypeAccessorNames (← getMainGoal) (some ctorTypes)
  if !accNames.isEmpty then
    let accTerms ← accNames.mapM fun n =>
      `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
    let accSep : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," :=
      Syntax.TSepArray.ofElems (accTerms.map fun s => ⟨s.raw⟩)
    evalTactic (← `(tactic|
      try simp only [$accSep,*,
        false_iff, iff_false, true_iff, iff_true,
        and_true, true_and, and_false, false_and,
        not_true_eq_false, not_false_eq_true, not_not]))
  else
    evalTactic (← `(tactic|
      try simp only [false_iff, iff_false, true_iff, iff_true, not_not]))
  evalTactic (← `(tactic| try intros))
  let _ ← normalizeImpFalse
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  -- Apply modus ponens on `(∃ x, P x) → Q` hypotheses (e.g. `choose_spec_*`
  -- axioms emitted for Verus `choose|k| P(k)`) BEFORE unpacking `∃` so the
  -- witness term `Vermilion.chooseSpec P` receives its defining properties!
  let chooseApps ← (← getMainGoal).withContext do
    let mut exHyps : Array (FVarId × Expr) := #[]
    let mut impHyps : Array (FVarId × Expr × Expr) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if ty.isAppOf ``Exists then
        exHyps := exHyps.push (decl.fvarId, ty)
      else if ty.isArrow then
        let dom := ty.bindingDomain!.cleanupAnnotations
        if dom.isAppOf ``Exists then
          impHyps := impHyps.push (decl.fvarId, dom, ty.bindingBody!.cleanupAnnotations)
    let mut matched : Array (FVarId × FVarId × Expr) := #[]
    for (impFid, dom, body) in impHyps do
      for (exFid, exTy) in exHyps do
        if ← isDefEq dom exTy then
          matched := matched.push (impFid, exFid, body)
          break
    return matched
  for ((impFid, exFid, body), idx) in chooseApps.zipIdx do
    let g ← getMainGoal
    let prf := mkApp (mkFVar impFid) (mkFVar exFid)
    let g' ← g.assert (Name.mkSimple s!"_vrml_choose_{idx}") body prf
    let (_, g'') ← g'.intro1
    replaceMainGoal [g'']
  if !chooseApps.isEmpty then
    evalTactic (← `(tactic| try casesm* _ ∧ _))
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
  -- Normalize `Seq` lengths/indexing and in-range `emod` clips across context
  collapseInRangeEmods (allowOmega := false)
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    try simp (disch := omega) only [
      Vermilion.Seq.len_subrange, Vermilion.Seq.len_dropLast,
      Vermilion.Seq.len_push, Vermilion.Seq.len_update,
      Vermilion.Seq.index_dropLast, Vermilion.Seq.index_dropLast_of_lt_len,
      Vermilion.Seq.index_subrange, Vermilion.Seq.subrange_all,
      Vermilion.Seq.dropLast_push, Vermilion.Seq.last_push,
      Vermilion.Seq.dropLast_update_last, Vermilion.Seq.last_update_last,
      Vermilion.Seq.dropLast_subrange, Vermilion.Seq.dropLast_subrange_succ,
      Vermilion.Seq.last_subrange, Vermilion.Seq.last_subrange_succ,
      Vermilion.Seq.subrange_zero_update_of_ge] at *))
  if (← getUnsolvedGoals).isEmpty then return
  -- Scan goal + local context for candidate `Int` terms:
  -- occurring `Seq.index` indices (symbolic or literal) + `Int` local vars +
  -- `Int`-typed field projections in the target.
  let (intVars, seqIdxs, goalIntTerms, q1Unguarded, q1Guarded, q1TypeInv, q2Adj, q2Pair) ←
    (← getMainGoal).withContext do
      let g ← getMainGoal
      let mut intVars : Array Expr := #[]
      let mut seqIdxs : Array Expr := #[]
      let mut goalIntTerms : Array Expr := #[]
      let mut q1Unguarded : Array (FVarId × Expr) := #[]
      -- Curried 1-var guarded: (fid, guards (with bvar 0 = x), body (with bvar 0 = x))
      let mut q1Guarded : Array (FVarId × Array Expr × Expr) := #[]
      let mut q1TypeInv : Array (FVarId × Expr × Expr) := #[]
      let mut q2Adj : Array (FVarId × Expr × Expr) := #[]
      let mut q2Pair : Array (FVarId × Expr × Expr) := #[]
      let goalType ← instantiateMVars (← g.getType)
      let mut roots : Array Expr := #[goalType]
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
                -- Collect up to 3 curried non-dependent guards (`∀ x, G1 x → G2 x → P x`)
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
      -- Collect ground (no loose bvars) `Seq.index _ idx` terms across context & goal
      let mut stack : Array Expr := roots
      let mut steps : Nat := 0
      while stack.size > 0 && steps < 40000 do
        steps := steps + 1
        let e := stack.back!.cleanupAnnotations
        stack := stack.pop
        match e.getAppFnArgs with
        | (``Vermilion.Seq.index, #[_, _, _, idx]) =>
          let idx := idx.cleanupAnnotations
          if !idx.hasLooseBVars && seqIdxs.size < 12 then
            unless seqIdxs.any (· == idx) do seqIdxs := seqIdxs.push idx
        | _ => pure ()
        match e with
        | .app f a => stack := (stack.push f).push a
        | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
        | .letE _ t v b _ => stack := ((stack.push t).push v).push b
        | .mdata _ b | .proj _ _ b => stack := stack.push b
        | _ => pure ()
      -- Collect up to 4 ground `Int`-typed field-accessor expressions in the goal
      -- (e.g. `union[k*].hi` for curried `∀ x : u64, lo ≤ x < hi → ...` specs).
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
      pure (intVars, seqIdxs, goalIntTerms, q1Unguarded, q1Guarded, q1TypeInv, q2Adj, q2Pair)
  if q1Unguarded.isEmpty && q1Guarded.isEmpty && q1TypeInv.isEmpty && q2Adj.isEmpty && q2Pair.isEmpty then
    throwError "quant_saturate: no universal Int quantifiers in context"
  -- Combined candidate pool (prioritize occurring `Seq.index` terms, then `Int` vars,
  -- then goal `Int` accessor terms, then `0`)
  let mut cands : Array Expr := seqIdxs
  for v in intVars do
    if cands.size < 14 && !cands.any (· == v) then
      cands := cands.push v
  for gt in goalIntTerms do
    if cands.size < 16 && !cands.any (· == gt) then
      cands := cands.push gt
  let zeroExpr : Expr := mkIntLit 0
  if !seqIdxs.isEmpty && cands.size < 16 && !cands.any (· == zeroExpr) then
    cands := cands.push zeroExpr
  let oneExpr : Expr := mkIntLit 1
  let mkAdd1 (e : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[e, oneExpr]
  let mkSub1 (e : Expr) : MetaM Expr := mkAppM ``HSub.hSub #[e, oneExpr]
  let mut budget : Nat := 48
  -- Helper: try discharging `guardTy` with pure `omega` (never `simp_all`,
  -- which would burn thousands of heartbeats on every false candidate guard).
  -- IMPORTANT: on success, keep the updated environment so auxiliary lemmas
  -- synthesized by `omega` (e.g. `._proof_1_*`) remain defined for the kernel!
  -- Only restore `saved` on failure.
  let tryProveGuard (guardTy : Expr) : TacticM (Option Expr) := do
    let g ← getMainGoal
    let saved ← Tactic.saveState
    let res ← tryCatchRuntimeEx (do
      let m ← g.withContext do mkFreshExprMVar guardTy
      setGoals [m.mvarId!]
      let ok ← tryTactic? (evalTactic (← `(tactic| omega)))
      if ok.isSome && (← getUnsolvedGoals).isEmpty then
        let prf ← instantiateMVars m
        setGoals [g]
        return some prf
      else
        saved.restore
        return none)
      (fun _ => do saved.restore; return none)
    return res
  -- Helper: assert `proof : prop` into the current main goal
  let assertFact (name : Name) (prop proof : Expr) : TacticM Unit := do
    let g ← getMainGoal
    let g' ← g.assert name prop proof
    let (_, g'') ← g'.intro1
    replaceMainGoal [g'']
  let mut factIdx : Nat := 0
  -- Prioritize domain invariants before generic element-range type invariants:
  -- 1. Unguarded 1-var `∀ x : Int, P x`: instantiate at `Int` local vars
  for (fid, body) in q1Unguarded do
    for v in intVars do
      if budget == 0 then break
      let prop := body.instantiate1 v
      let prf := mkApp (mkFVar fid) v
      assertFact (Name.mkSimple s!"_vrml_q1u_{factIdx}") prop prf
      factIdx := factIdx + 1
      budget := budget - 1
  -- 2. Guarded 2-var adjacent `∀ i j : Int, (... ∧ j = i + 1 ∧ ...) → P i j`
  for (fid, guard, body) in q2Adj do
    for t in cands do
      if budget == 0 then break
      let tPlus1 ← (← getMainGoal).withContext do mkAdd1 t
      let tMinus1 ← (← getMainGoal).withContext do mkSub1 t
      for (a, b) in #[(t, tPlus1), (tMinus1, t)] do
        if budget == 0 then break
        let guardT := guard.instantiateRev #[a, b]
        if let some gPrf ← tryProveGuard guardT then
          let prop := body.instantiateRev #[a, b]
          let prf := mkApp3 (mkFVar fid) a b gPrf
          assertFact (Name.mkSimple s!"_vrml_q2a_{factIdx}") prop prf
          factIdx := factIdx + 1
          budget := budget - 1
  -- 3. Guarded 1-var `∀ x : Int, G1 x → ... → P x` (supports curried guards)
  for (fid, guards, body) in q1Guarded do
    for t in cands do
      if budget == 0 then break
      let mut gPrfs : Array Expr := #[]
      let mut allOk := true
      for gd in guards do
        let guardT := gd.instantiate1 t
        if let some gPrf ← tryProveGuard guardT then
          gPrfs := gPrfs.push gPrf
        else
          allOk := false
          break
      if allOk then
        let prop := body.instantiate1 t
        let prf := mkAppN (mkApp (mkFVar fid) t) gPrfs
        assertFact (Name.mkSimple s!"_vrml_q1_{factIdx}") prop prf
        factIdx := factIdx + 1
        budget := budget - 1
  -- 4. Guarded 2-var general pairs `∀ a b : Int, G a b → P a b`
  for (fid, guard, body) in q2Pair do
    for t1 in cands do
      for t2 in cands do
        if budget == 0 then break
        if t1 == t2 then continue
        let guardT := guard.instantiateRev #[t1, t2]
        if let some gPrf ← tryProveGuard guardT then
          let prop := body.instantiateRev #[t1, t2]
          let prf := mkApp3 (mkFVar fid) t1 t2 gPrf
          assertFact (Name.mkSimple s!"_vrml_q2p_{factIdx}") prop prf
          factIdx := factIdx + 1
          budget := budget - 1
  -- 4b. Synthetic per-element type invariants (`vrml_i*`), ONLY when a curried
  -- multi-guard quantifier (e.g. `∀ x, inUnsignedRange 64 x → ...`) is present
  -- and ONLY on occurring `seqIdxs` (capped at 6) to avoid bloating single-guard loops.
  if q1Guarded.any (fun q => q.2.1.size ≥ 2) then
    let mut typeBudget : Nat := 6
    for (fid, guard, body) in q1TypeInv do
      for t in seqIdxs do
        if typeBudget == 0 then break
        let guardT := guard.instantiate1 t
        if let some gPrf ← tryProveGuard guardT then
          let prop := body.instantiate1 t
          let prf := mkApp2 (mkFVar fid) t gPrf
          assertFact (Name.mkSimple s!"_vrml_q1t_{factIdx}") prop prf
          factIdx := factIdx + 1
          typeBudget := typeBudget - 1
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  -- Second pass for curried 1-var quantifiers whose guard needed `q1TypeInv`
  -- (e.g. `inUnsignedRange 64 (union[k*].hi)` unlocked above).
  if !q1TypeInv.isEmpty && !goalIntTerms.isEmpty then
    for (fid, guards, body) in q1Guarded do
      if guards.size < 2 then continue
      for t in goalIntTerms do
        if budget == 0 then break
        let mut gPrfs : Array Expr := #[]
        let mut allOk := true
        for gd in guards do
          let guardT := gd.instantiate1 t
          if let some gPrf ← tryProveGuard guardT then
            gPrfs := gPrfs.push gPrf
          else
            allOk := false
            break
        if allOk then
          let prop := body.instantiate1 t
          let prf := mkAppN (mkApp (mkFVar fid) t) gPrfs
          assertFact (Name.mkSimple s!"_vrml_q1g_{factIdx}") prop prf
          factIdx := factIdx + 1
          budget := budget - 1
    evalTactic (← `(tactic| try casesm* _ ∧ _))
  evalTactic (← `(tactic|
    try simp only [
      Int.sub_add_cancel, Int.add_sub_cancel,
      Int.add_zero, Int.zero_add, Int.sub_zero] at *))
  -- 5. If goal is `∃ i : Int, P i`, try each candidate witness
  let goalTy ← (← getMainGoal).withContext do
    return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if goalTy.isAppOf ``Exists then
    let mut solved := false
    for t in cands do
      let saved ← Tactic.saveState
      let ok ← tryCatchRuntimeEx (do
        let stx ← (← getMainGoal).withContext do Lean.PrettyPrinter.delab t
        evalTactic (← `(tactic| refine ⟨$stx, ?_⟩))
        evalTactic (← `(tactic| first | omega | (simp_all; omega)))
        return (← getUnsolvedGoals).isEmpty)
        (fun _ => do saved.restore; return false)
      if ok then
        solved := true
        break
      else
        saved.restore
    if solved then return
  -- 6. Close the saturated goal (including case-splitting up to 2 arithmetic
  -- branch-join implication antecedents or loop-step `a < bound + 1` bounds).
  let closeAttempt ← tryTactic? (evalTactic (← `(tactic|
    first
      | assumption
      | omega
      | (split_ifs <;> first | assumption | omega))))
  if closeAttempt.isSome && (← getUnsolvedGoals).isEmpty then return
  -- Collect up to 2 arithmetic split conditions:
  -- (a) arithmetic implication antecedents (`a < b → ...`, `a = b → ...`)
  -- (b) loop-step induction splits (`a < bound + 1` -> `a < bound`)
  let impAnts ← (← getMainGoal).withContext do
    let mut out : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if !ty.isArrow then continue
      let ant := ty.bindingDomain!.cleanupAnnotations
      let body := ty.bindingBody!.cleanupAnnotations
      if body.isConstOf ``False then continue
      match ant.getAppFnArgs with
      | (``LT.lt, _) | (``LE.le, _) | (``GT.gt, _) | (``GE.ge, _) | (``Eq, _) =>
        if out.size < 2 && !out.any (· == ant) then
          out := out.push ant
      | _ => pure ()
    if out.size < 2 then
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        match ty.getAppFnArgs with
        | (``LT.lt, #[t, _, lhs, rhs]) =>
          if t.cleanupAnnotations.isConstOf ``Int then
            let lhs := lhs.cleanupAnnotations
            match rhs.cleanupAnnotations.getAppFnArgs with
            | (``HAdd.hAdd, #[_, _, _, _, bound, one]) =>
              if lhs.isFVar && bound.cleanupAnnotations.isFVar && one.cleanupAnnotations.int? == some 1 then
                let ltPred ← mkAppM ``LT.lt #[lhs, bound.cleanupAnnotations]
                if out.size < 2 && !out.any (· == ltPred) then
                  out := out.push ltPred
            | _ => pure ()
        | _ => pure ()
    return out
  if !impAnts.isEmpty then
    let saved ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (do
      let mut splitNames : Array Name := #[]
      for (ant, idx) in impAnts.zipIdx do
        let stx ← (← getMainGoal).withContext do Lean.PrettyPrinter.delab ant
        let hName := Name.mkSimple s!"_vrml_qs_split_{idx}"
        let hId := mkIdent hName
        splitNames := splitNames.push hName
        evalTactic (← `(tactic| all_goals try by_cases $hId : $stx))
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
            ``true_implies, ``false_implies, ``not_true_eq_false, ``not_false_eq_true]
        postSplitGoals := postSplitGoals ++ (← getGoals)
      setGoals postSplitGoals
      evalTactic (← `(tactic| all_goals try omega))
      -- On each remaining branch:
      -- (a) substitute any pair of `Int` local vars proved equal by `omega` (e.g. `a = j`),
      -- (b) re-instantiate `q1Guarded`/`q2Pair` on the newly strengthened bounds (e.g. `a < j`),
      -- (c) fire arithmetic modus ponens (`P → Q` where `P` is proved by `omega`),
      -- (d) collapse in-range `%` clips and close.
      let openGoals ← getGoals
      let mut stillOpen : List MVarId := []
      for og in openGoals do
        setGoals [og]
        for idx1 in List.range intVars.size do
          if (← getUnsolvedGoals).isEmpty then break
          for idx2 in List.range intVars.size do
            if (← getUnsolvedGoals).isEmpty then break
            if idx2 ≤ idx1 then continue
            let v1 := intVars[idx1]!
            let v2 := intVars[idx2]!
            let curG ← getMainGoal
            let okBoth ← curG.withContext do
              match v1, v2 with
              | .fvar f1, .fvar f2 => return (← getLCtx).contains f1 && (← getLCtx).contains f2
              | _, _ => return false
            if !okBoth then continue
            let eqTy ← curG.withContext do mkEq v1 v2
            if let some eqPrf ← tryProveGuard eqTy then
              let curG ← getMainGoal
              let g' ← curG.assert `_vrml_qs_eq eqTy eqPrf
              let (_, g'') ← g'.intro1
              setGoals [g'']
              evalTactic (← `(tactic| try subst_vars))
              evalTactic (← `(tactic| try omega))
        if (← getUnsolvedGoals).isEmpty then continue
        -- Re-instantiate `q1Guarded` on live `intVars` with strengthened branch bounds
        let mut brBudget : Nat := 8
        let mut brFactIdx : Nat := 0
        for (fid, guards, body) in q1Guarded do
          if brBudget == 0 || (← getUnsolvedGoals).isEmpty then break
          let hasFid ← (← getMainGoal).withContext do return (← getLCtx).contains fid
          if !hasFid then continue
          for v in intVars do
            if brBudget == 0 || (← getUnsolvedGoals).isEmpty then break
            let hasV ← (← getMainGoal).withContext do
              match v with | .fvar f => return (← getLCtx).contains f | _ => return true
            if !hasV then continue
            let mut gPrfs : Array Expr := #[]
            let mut allOk := true
            for gd in guards do
              let guardT := gd.instantiate1 v
              if let some gPrf ← tryProveGuard guardT then
                gPrfs := gPrfs.push gPrf
              else
                allOk := false
                break
            if allOk then
              let prop := body.instantiate1 v
              let prf := mkAppN (mkApp (mkFVar fid) v) gPrfs
              assertFact (Name.mkSimple s!"_vrml_q1b_{brFactIdx}") prop prf
              brFactIdx := brFactIdx + 1
              brBudget := brBudget - 1
        -- Fire modus ponens on simple `P → Q` hyps whose `P` is now proved by `omega`
        let mpHyps ← (← getMainGoal).withContext do
          let mut out : Array (FVarId × Expr × Expr) := #[]
          for decl in ← getLCtx do
            if decl.isImplementationDetail then continue
            let ty := (← instantiateMVars decl.type).cleanupAnnotations
            if ty.isArrow then
              let dom := ty.bindingDomain!.cleanupAnnotations
              let body := ty.bindingBody!.cleanupAnnotations
              if !body.isConstOf ``False then
                match dom.getAppFnArgs with
                | (``LT.lt, _) | (``LE.le, _) | (``GT.gt, _) | (``GE.ge, _) | (``Eq, _) =>
                  if out.size < 8 then out := out.push (decl.fvarId, dom, body)
                | _ => pure ()
          return out
        for (mpFid, dom, body) in mpHyps do
          if let some dPrf ← tryProveGuard dom then
            assertFact (Name.mkSimple s!"_vrml_mp_{brFactIdx}") body (mkApp (mkFVar mpFid) dPrf)
            brFactIdx := brFactIdx + 1
        evalTactic (← `(tactic| try casesm* _ ∧ _))
        collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
        evalTactic (← `(tactic| all_goals try first | assumption | omega | (simp_all; omega) | grind))
        stillOpen := stillOpen ++ (← getGoals)
      setGoals stillOpen
      return (← getUnsolvedGoals).isEmpty)
      (fun _ => do saved.restore; return false)
    if ok then return
    saved.restore
  evalTactic (← `(tactic| first | (simp_all; omega) | grind))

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
  collapseInRangeEmods (allowOmega := false)
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    try simp (disch := omega) only [
      Vermilion.Seq.len_subrange, Vermilion.Seq.len_dropLast,
      Vermilion.Seq.index_dropLast, Vermilion.Seq.index_dropLast_of_lt_len,
      Vermilion.Seq.index_subrange, Vermilion.Seq.subrange_all,
      Vermilion.Seq.dropLast_subrange, Vermilion.Seq.dropLast_subrange_succ,
      Vermilion.Seq.last_subrange, Vermilion.Seq.last_subrange_succ] at *))
  if (← getUnsolvedGoals).isEmpty then return
  let ok ← tryTactic? (evalTactic (← `(tactic| omega)))
  if ok.isSome && (← getUnsolvedGoals).isEmpty then return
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
    evalTactic (← `(tactic| all_goals first | rfl | assumption | omega))
    unless (← getUnsolvedGoals).isEmpty do
      throwError "fast simp_disch_omega left goals")
  if fastOk.isSome && (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    ((try simp (disch := vrml_side_omega) [Vermilion.emod_emod_of_le, *]); (try omega))))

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
    ("omega", rungBudget, ← `(tactic| omega)),
    -- A bit-vector goal over variables pinned to literals by equations in
    -- context (`x = 3 ⊢ Bits.band 8 x 1 = 1`, the `by (bit_vector)
    -- requires` shape): substitute them and evaluate the prelude bit
    -- operations. Deliberately NOT `decide`: kernel evaluation would also
    -- unfold hidden or opaque user spec fns and break Verus's visibility
    -- verdicts (`hide`, `#[verifier::opaque]`). Only the listed prelude
    -- definitions are unfolded.
    ("subst_bits", rungBudget, ← `(tactic| (subst_vars; vrml_eval_bits))),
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
    ("split_ifs_hyps", saturateBudget,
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
    ("datatype_cases", saturateBudget, ← `(tactic| vrml_datatype_cases)),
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
    ("scalar_saturate", saturateBudget, ← `(tactic| vrml_scalar_saturate)),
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

/-- Default automation hook: normalize, then climb the ladder on every
remaining goal. -/
macro "vrml" : tactic =>
  `(tactic| (vrml_norm; all_goals vrml_ladder))

/-- `vrml [f, g, …]` additionally unfolds the listed definitions during
normalization — the per-obligation visibility hook of the no-fuel
spec-function design (a revealed function's name is listed; a hidden one
is not). -/
macro "vrml" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (vrml_norm [$ids,*]; all_goals vrml_ladder))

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
