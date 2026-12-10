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

private theorem usizeMod_bounds :
    4294967296 ≤ Vermilion.usizeMod ∧ Vermilion.usizeMod ≤ 18446744073709551616 := by
  rcases Vermilion.usizeMod_cases' with h | h <;> rw [h] <;> decide

open Lean Meta Elab Tactic in
/-- Assert non-splitting `usizeMod` bounds (`4294967296 ≤ usizeMod ≤ 2^64`)
when `Vermilion.usizeMod` appears in the goal or hypotheses. Used in Stages 0-2
to keep a single goal instead of eagerly duplicating work into 32-bit and 64-bit
subgoals. -/
private def assertUsizeBoundsNoSplit : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let goal ← getMainGoal
  let mentions (e : Expr) : MetaM Bool := do
    return (← instantiateMVars e).containsConst (· == ``Vermilion.usizeMod)
  let alreadyHas ← goal.withContext do
    for decl in ← getLCtx do
      if decl.userName == `_vrml_usize_bounds then return true
    return false
  if alreadyHas then return
  let mut found ← goal.withContext do mentions (← goal.getType)
  unless found do
    found ← goal.withContext do
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          if ← mentions decl.type then
            return true
      return false
  if found then
    let ty ← goal.withContext do inferType (mkConst ``usizeMod_bounds)
    let g' ← goal.assert `_vrml_usize_bounds ty (mkConst ``usizeMod_bounds)
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']

open Lean Meta Elab Tactic in
/-- When the goal or a hypothesis mentions the symbolic word modulus
`Vermilion.usizeMod` (an unpinned crate's `usize`/`isize`, issue #26), split
on its two possible values and substitute each ONLY in the target/hypotheses
that actually mention `Vermilion.usizeMod` (avoiding full-context `simp at *`
over unrelated huge specs). -/
elab "vrml_usize_facts" : tactic => do
  let goal ← getMainGoal
  let mentions (e : Expr) : MetaM Bool := do
    return (← instantiateMVars e).containsConst (· == ``Vermilion.usizeMod)
  let mut found ← goal.withContext do mentions (← goal.getType)
  unless found do
    found ← goal.withContext do
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          if ← mentions decl.type then
            return true
      return false
  if found then
    evalTactic (← `(tactic| rcases Vermilion.usizeMod_cases' with _vrml_usize | _vrml_usize))
    let gs ← getGoals
    let mut rem : List MVarId := []
    for g in gs do
      let eqFid? ← g.withContext do
        for decl in ← getLCtx do
          if decl.userName.eraseMacroScopes == `_vrml_usize then
            return some decl.fvarId
        return none
      match eqFid? with
      | none => rem := rem ++ [g]
      | some eqFid =>
        let (ctx, toSimp, simpTgt) ← g.withContext do
          let mut st : SimpTheorems := {}
          st ← st.add (.fvar eqFid) #[] (mkFVar eqFid)
          st ← st.addConst ``Vermilion.emod_usize32
          st ← st.addConst ``Vermilion.emod_usize64
          let mut fids : Array FVarId := #[]
          for decl in ← getLCtx do
            if decl.isImplementationDetail || decl.fvarId == eqFid then continue
            if ← mentions decl.type then
              fids := fids.push decl.fvarId
          let stgt ← mentions (← g.getType)
          return (← Simp.mkContext { failIfUnchanged := false } #[st], fids, stgt)
        if simpTgt || !toSimp.isEmpty then
          match (← simpGoal g ctx (simplifyTarget := simpTgt) (fvarIdsToSimp := toSimp)).1 with
          | none => pure ()
          | some (_, g') => rem := rem ++ [g']
        else
          rem := rem ++ [g]
    setGoals rem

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
/-- Fast O(1) check whether `vrml_norm` can actually do any work on the current
goal (avoids re-running `vrml_reduce_dite_pre` + `simp ... at *` inside
`vrml_scalar_saturate` / `vrml_guard_split` when `finishVrmlNorm` already ran). -/
private def goalNeedsVrmlNorm : TacticM Bool := do
  let g? ← try some <$> getMainGoal catch _ => pure none
  let some g := g? | return false
  g.withContext do
    let isNormConst (n : Name) : Bool :=
      n == ``Vermilion.inUnsignedRange || n == ``Vermilion.inSignedRange ||
      n == ``Vermilion.natClip || n == ``Vermilion.sclip || n == ``Vermilion.iteP
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if tgt.containsConst isNormConst then return true
    let mut hasUsize := tgt.containsConst (· == ``Vermilion.usizeMod)
    let mut hasUsizeEq := false
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if ty.containsConst isNormConst then return true
      if !hasUsize && ty.containsConst (· == ``Vermilion.usizeMod) then
        hasUsize := true
      if !hasUsizeEq then
        match ty.getAppFnArgs with
        | (``Eq, #[_, lhs, _]) =>
          if lhs.cleanupAnnotations.isConstOf ``Vermilion.usizeMod then
            hasUsizeEq := true
        | _ => pure ()
    return hasUsize && !hasUsizeEq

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
private def runScalarSaturate (doNorm : Bool) : TacticM Unit := do
  if doNorm then
    if ← goalNeedsVrmlNorm then
      evalTactic (← `(tactic| vrml_norm))
  let hasSeqUpd0 ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    return tgt.containsConst fun n =>
      n == ``Vermilion.Seq.update || n == ``Vermilion.Seq.fill
  if hasSeqUpd0 then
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
  let initBudget := budget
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
  -- normalize when Pass 2 added facts, and ALWAYS split conjunctions so pass 3
  -- sees `0 ≤ x` / `x < c` atom bounds even when 0 bounded foralls fired.
  if budget < initBudget then
    if ← goalNeedsVrmlNorm then
      evalTactic (← `(tactic| vrml_norm))
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  -- bit↔arithmetic bridge (issue #35 / DL4): only run when `emod` or `Bits.*`
  -- actually appear in the goal or hypotheses!
  let (ssHasEmod, ssHasBits) ← (← getMainGoal).withContext do
    let isEmod (n : Name) : Bool := n == ``Vermilion.emod || n == ``HMod.hMod
    let isBit (n : Name) : Bool :=
      n == ``Vermilion.Bits.bor || n == ``Vermilion.Bits.shl ||
      n == ``Vermilion.Bits.shr || n == ``Vermilion.Bits.bxor
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    let mut he := tgt.containsConst isEmod
    let mut hb := tgt.containsConst isBit
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if he && hb then break
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if !he && ty.containsConst isEmod then he := true
      if !hb && ty.containsConst isBit then hb := true
    return (he, hb)
  if ssHasEmod then
    evalTactic (← `(tactic|
      try simp (disch := omega) only [Vermilion.emod_eq_self_of_ediv_eq_zero,
        Vermilion.emod_emod_of_le] at *))
  if ssHasBits then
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
    if ssHasEmod then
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

elab "vrml_scalar_saturate" : tactic => runScalarSaturate true
elab "vrml_scalar_saturate_nonorm" : tactic => runScalarSaturate false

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
private def runGuardSplit (doNorm : Bool) : TacticM Unit := do
  if doNorm then
    if ← goalNeedsVrmlNorm then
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
  -- Depth-first fail-fast over split branches
  for g in (← getGoals) do
    setGoals [g]
    evalTactic (← `(tactic| simp_all))
    if !(← getUnsolvedGoals).isEmpty then
      evalTactic (← `(tactic| omega))
    unless (← getUnsolvedGoals).isEmpty do
      throwError "guard_split: branch left open"
  setGoals []

elab "vrml_guard_split" : tactic => runGuardSplit true
elab "vrml_guard_split_nonorm" : tactic => runGuardSplit false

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

private def exprSmallEnough (root : Lean.Expr) (limit : Nat) : Bool := Id.run do
  let mut cnt : Nat := 0
  let mut st : Array Lean.Expr := #[root]
  while !st.isEmpty do
    if cnt ≥ limit then return false
    let e := st.back!
    st := st.pop
    cnt := cnt + 1
    match e with
    | .app f a => st := (st.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => st := (st.push t).push b
    | .letE _ t v b _ => st := ((st.push t).push v).push b
    | .mdata _ b | .proj _ _ b => st := st.push b
    | _ => pure ()
  return true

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
  let isLarge : Bool ← g.withContext do return decide ((← getLCtx).decls.size ≥ 85)
  let toSimp ← g.withContext do
    if !isLarge then
      let mut ids : Array FVarId := #[]
      for decl in ← getLCtx do
        if !decl.isImplementationDetail && !keepFVars.contains decl.fvarId then
          ids := ids.push decl.fvarId
      return ids
    let mut keepUsedFVs : Std.HashSet FVarId := {}
    let mut keepUsedConsts : Std.HashSet Name := {}
    for fid in keepFVars do
      let kty := (← instantiateMVars (← fid.getType)).cleanupAnnotations
      for fv in (collectFVars {} kty).fvarIds do
        keepUsedFVs := keepUsedFVs.insert fv
      for c in kty.getUsedConstants do
        if c != ``Not && c != ``And && c != ``Or && c != ``Eq && c != ``Ne &&
           c != ``LE.le && c != ``LT.lt && c != ``GE.ge && c != ``GT.gt &&
           c != ``Int && c != ``Nat && c != ``True && c != ``False then
          keepUsedConsts := keepUsedConsts.insert c
    let mut ids : Array FVarId := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if keepFVars.contains decl.fvarId then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      -- Keep all small non-quantified hypotheses (so `extraConsts` like `true_implies`
      -- and `eq_self` never regress `require_file_backed_rx_range`), and skip
      -- unrelated universal quantifiers (`∀ x, ...`) or giant unfolded hypotheses
      -- that neither contain `ite`/`dite` nor share an FVar/constant with `keepFVars`.
      let isUniv := ty.isForall && !ty.isArrow
      let sharesKeep :=
        if !keepUsedFVs.isEmpty then
          (collectFVars {} ty).fvarIds.any (keepUsedFVs.contains ·)
        else if !keepUsedConsts.isEmpty then
          ty.getUsedConstants.any (keepUsedConsts.contains ·)
        else true
      let hasIteOrChoose := ty.containsConst (fun n => n == ``ite || n == ``dite || n == ``Vermilion.chooseSpec)
      let relevant :=
        if hasIteOrChoose || sharesKeep then true
        else if isUniv then false
        else exprSmallEnough ty 3000
      if relevant then
        ids := ids.push decl.fvarId
    return ids
  if !isLarge then
    let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
    match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
    | none => replaceMainGoal []
    | some (_, g') => replaceMainGoal [g']
    return
  let limHb : Nat := 6000 * 1000
  let saved ← Tactic.saveState
  let outerCtx ← readThe Core.Context
  let hb ← IO.getNumHeartbeats
  let capHb : Nat :=
    if outerCtx.maxHeartbeats == 0 then limHb
    else
      let used := hb - outerCtx.initHeartbeats
      if used >= outerCtx.maxHeartbeats then 0
      else min limHb (outerCtx.maxHeartbeats - used)
  if capHb == 0 then return
  let _ ← tryCatchRuntimeEx (withoutRecover do
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := hb, maxHeartbeats := capHb }) do
      let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
      match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
      | none => replaceMainGoal []
      | some (_, g') => replaceMainGoal [g']
      pure true)
    (fun _ => do saved.restore; pure false)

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
private def fastOmegaCloseGoal (g : MVarId) (maxHb : Nat := 4000) : MetaM Bool := do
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
  let calcCap (limit : Nat) : MetaM Nat := do
    let outerCtx ← readThe Core.Context
    let hb ← IO.getNumHeartbeats
    if outerCtx.maxHeartbeats == 0 then return limit * 1000
    let used := hb - outerCtx.initHeartbeats
    if used >= outerCtx.maxHeartbeats then return 0
    return min (limit * 1000) (outerCtx.maxHeartbeats - used)
  let isSmallOmega : Bool ← g.withContext do return decide ((← getLCtx).decls.size < 85)
  -- Tier-1 clean linear fast-path: ONLY on large contexts (≥ 85 decls) where
  -- huge nested `checked_add` `ite` chains and `ControlFlow` `?` hypotheses
  -- cause `omega` to split 2^k irrelevant cases. Falls through on failure.
  let tier1Ok ← if isSmallOmega then pure false else do
    let isHeavyConst (n : Name) : Bool :=
      n == ``ite || n == ``dite || n == ``Vermilion.iteP || n == ``Vermilion.chooseSpec ||
      match n with
      | .str _ s =>
        s == "ControlFlow" || s == "is_Break" || s == "is_Continue" ||
        s == "get_Break__0" || s == "get_Continue__0" || s == "tuple_2" ||
        s == "is_Some" || s == "is_None" || s == "is_Ok" || s == "is_Err"
      | _ => false
    let tier1FVars? : Option (Array FVarId) ← g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      if tgt.isConstOf ``False || tgt.containsConst isHeavyConst || !exprSmallEnough tgt 250 then
        return none
      let mut clean : Array FVarId := #[]
      let mut skippedHeavy := false
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if !(← isProp ty) then continue
        if ty.isForall && !(ty.isArrow && ty.bindingBody!.cleanupAnnotations.isConstOf ``False) then
          continue
        if ty.isAppOf ``Iff || ty.isAppOf ``Exists then continue
        if ty.containsConst isHeavyConst || !exprSmallEnough ty 250 then
          skippedHeavy := true
          continue
        clean := clean.push decl.fvarId
      -- Only run Tier-1 when there were actually heavy hypotheses to skip!
      if !skippedHeavy then return none
      return some clean
    match tier1FVars? with
    | none => pure false
    | some cleanFVars =>
      let cap1 ← calcCap (min maxHb 2000)
      if cap1 == 0 then pure false
      else
        let hb1 ← IO.getNumHeartbeats
        let saved1 ← saveState
        let ok1 ← tryCatchRuntimeEx (do
          withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := hb1, maxHeartbeats := cap1 }) do
            let preFVars ← g.withContext do
              let mut s : Std.HashSet FVarId := {}
              for d in ← getLCtx do s := s.insert d.fvarId
              pure s
            let some gContra ← g.falseOrByContra | return true
            let allFacts ← gContra.withContext do
              let mut extras : List Expr := []
              for d in ← getLCtx do
                if !d.isImplementationDetail && !preFVars.contains d.fvarId then
                  if ← isProp d.type then
                    extras := mkFVar d.fvarId :: extras
              pure (extras ++ cleanFVars.toList.map mkFVar)
            gContra.withContext do
              Lean.Elab.Tactic.Omega.omega allFacts gContra
            return true)
          (fun _ => do saved1.restore; return false)
        if !ok1 then saved1.restore
        pure ok1
  if tier1Ok then return true
  let cap2 ← if isSmallOmega then pure 0 else calcCap maxHb
  if !isSmallOmega && cap2 == 0 then return false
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
    if isSmallOmega then
      gContra.withContext do
        Lean.Elab.Tactic.Omega.omega allFacts gContra
    else
      let hb2 ← IO.getNumHeartbeats
      withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := hb2, maxHeartbeats := cap2 }) do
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
private def tryFastOmega (maxHb : Nat := 4000) : TacticM Bool := do
  let origGoals ← getGoals
  let g :: restGoals := origGoals | return true
  if ← fastOmegaCloseGoal g (maxHb := maxHb) then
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
    let ok ← fastOmegaCloseGoal mvar.mvarId! (maxHb := 1500)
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
/-- Reducible-only reflexivity first (O(1), never unfolds specs), with a
strictly guarded (`300` hb) default-transparency `rfl` fallback ONLY on `Eq`
targets that contain an inductive constructor (e.g. `get_hi (HalfOpenInterval ...)`)
or a ground `Vermilion.Bits.*` expression (zero wasted heartbeats elsewhere). -/
elab "vrml_rfl" : tactic => do
  let okRed ← tryTactic? (withTransparency .reducible do evalTactic (← `(tactic| rfl)))
  if okRed.isSome then return
  let allowDefRfl ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    match tgt.getAppFnArgs with
    | (``Eq, #[_, lhs, rhs]) =>
      let env ← getEnv
      let hasCtor (e : Expr) : Bool :=
        e.containsConst fun n =>
          n.getRoot != `Nat && n.getRoot != `Int && n.getRoot != `Bool && env.isConstructor n
      let isGroundBits (e : Expr) : Bool :=
        !e.hasFVar && e.containsConst (fun n => n.toString.startsWith "Vermilion.Bits.")
      return exprSmallEnough tgt 200 &&
        (hasCtor lhs || hasCtor rhs || isGroundBits lhs || isGroundBits rhs)
    | _ => return false
  if !allowDefRfl then
    throwError "vrml_rfl failed"
  let hb ← IO.getNumHeartbeats
  withTheReader Core.Context (fun ctx =>
    { ctx with initHeartbeats := hb, maxHeartbeats := 300 * 1000 }) do
    evalTactic (← `(tactic| rfl))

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
      let accSet : Std.HashSet Name := accNames.foldl (init := {}) fun s n => s.insert n
      let toSimp ← g.withContext do
        let mut ids : Array FVarId := #[]
        for decl in ← getLCtx do
          unless decl.isImplementationDetail do
            let ty := (← instantiateMVars decl.type).cleanupAnnotations
            let hasIteOrAcc := ty.containsConst fun n =>
              n == ``ite || n == ``dite || accSet.contains n
            let isNonUnivBool := !(ty.isForall && !ty.isArrow) &&
              ty.containsConst (fun n => n == ``True || n == ``False || n == ``Not)
            if hasIteOrAcc || isNonUnivBool then
              ids := ids.push decl.fvarId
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
            { ctx with initHeartbeats := hb, maxHeartbeats := 1500 * 1000 }) do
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

private theorem vrml_band_le_right_of_nonneg {w : Nat} {x y : Int}
    (hy0 : 0 ≤ y) (hylt : y < (2 : Int) ^ w) :
    Vermilion.Bits.band w x y ≤ y := by
  have h1 : (BitVec.ofInt w x &&& BitVec.ofInt w y).toNat ≤ (BitVec.ofInt w y).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have h2 : ((BitVec.ofInt w y).toNat : Int) = y :=
    Vermilion.Bits.toNat_ofInt_of_range w y hy0 hylt
  simp only [Vermilion.Bits.band]
  omega

private theorem vrml_band_lt_of_lit {w : Nat} {x y m : Int}
    (hy0 : 0 ≤ y) (hylt : y < (2 : Int) ^ w) (hm : y < m) :
    Vermilion.Bits.band w x y < m :=
  Int.lt_of_le_of_lt (vrml_band_le_right_of_nonneg (x := x) hy0 hylt) hm

private theorem vrml_band_lt_usizeMod {w : Nat} {x y : Int}
    (hy0 : 0 ≤ y) (hylt : y < (2 : Int) ^ w) (h32 : y < 4294967296) :
    Vermilion.Bits.band w x y < Vermilion.usizeMod := by
  have hle := vrml_band_le_right_of_nonneg (x := x) hy0 hylt
  rcases Vermilion.usizeMod_cases' with h | h <;> omega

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
private def collapseInRangeEmods (allowOmega : Bool := true) (doReduceMod : Bool := true)
    (targetOnly : Bool := false) : TacticM Unit := do
  if doReduceMod then
    if targetOnly then
      evalTactic (← `(tactic| try simp only [Int.reduceMod]))
    else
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
      -- 2. Scan goal (+ context unless `targetOnly`) for unique mod/ediv terms
      let mut roots : Array Expr := #[(← instantiateMVars (← g.getType)).cleanupAnnotations]
      if !targetOnly then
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
          | (``Vermilion.Bits.band, #[wE, xE, yE]) =>
            let wE := wE.cleanupAnnotations
            let xE := xE.cleanupAnnotations
            let yE := yE.cleanupAnnotations
            if let (some wv, some yv) := (wE.nat?, yE.int?) then
              if yv ≥ 0 && wv ≤ 64 && yv < ((2 : Int) ^ wv) then
                try
                  let hLoB ← mkAppM ``Vermilion.Bits.band_nonneg #[wE, xE, yE]
                  let powE ← mkAppM ``HPow.hPow #[mkIntLit 2, wE]
                  let hy0 ← mkDecideProof (← mkAppM ``LE.le #[mkIntLit 0, yE])
                  let hylt ← mkDecideProof (← mkAppM ``LT.lt #[yE, powE])
                  if m.isConstOf ``Vermilion.usizeMod && yv < 4294967296 then
                    let h32 ← mkDecideProof (← mkAppM ``LT.lt #[yE, mkIntLit 4294967296])
                    let hLtB ← mkAppOptM ``vrml_band_lt_usizeMod
                      #[some wE, some xE, some yE, some hy0, some hylt, some h32]
                    bounds? := some (hLoB, hLtB)
                  else if let some mv := mv? then
                    if yv < mv then
                      let hm ← mkDecideProof (← mkAppM ``LT.lt #[yE, m])
                      let hLtB ← mkAppOptM ``vrml_band_lt_of_lit
                        #[some wE, some xE, some yE, some m, some hy0, some hylt, some hm]
                      bounds? := some (hLoB, hLtB)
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
    let toSimp ← if targetOnly then pure #[] else g.withContext do
      let mut ids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          if ty.containsConst (fun n => n == ``HMod.hMod || n == ``Vermilion.emod || n == ``Vermilion.ediv) then
            ids := ids.push decl.fvarId
      return ids
    let ctx ← g.withContext do Simp.mkContext { failIfUnchanged := false } #[st]
    match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := toSimp)).1 with
    | none => replaceMainGoal []; return
    | some (_, g') => replaceMainGoal [g']
    if doReduceMod then
      if targetOnly then
        evalTactic (← `(tactic| try simp only [Int.reduceMod]))
      else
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
  let accSet : Std.HashSet Name := accNames.foldl (init := {}) fun s n => s.insert n
  let simpAllWithAcc : TacticM Unit := do
    let g ← getMainGoal
    let toSimp ← g.withContext do
      let mut ids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          let rel := ty.containsConst fun n =>
            accSet.contains n || n == ``True || n == ``False || n == ``Not || n == ``Iff
          if rel then
            ids := ids.push decl.fvarId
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
  -- Depth-first fail-fast over all `split_ifs` branches: abort immediately on
  -- the first branch that cannot close instead of spending 15–31x work on siblings!
  let splitGoals ← getGoals
  for g0Branch in splitGoals do
    setGoals [g0Branch]
    simpAllWithAcc
    if (← getUnsolvedGoals).isEmpty then continue
    closeIfFalseHyp
    if (← getUnsolvedGoals).isEmpty then continue
    let _ ← normalizeImpFalse
    closeIfFalseHyp
    if (← getUnsolvedGoals).isEmpty then continue
    evalTactic (← `(tactic| try casesm* _ ∧ _))
    if (← getUnsolvedGoals).isEmpty then continue
    collapseInRangeEmods (allowOmega := true) (doReduceMod := false)
    if (← getUnsolvedGoals).isEmpty then continue
    let emodTargets ← (← getMainGoal).withContext do
      let check (e : Expr) : Bool :=
        e.containsConst (fun n => n == ``Vermilion.emod || n == ``HMod.hMod)
      let tgtM := check (← instantiateMVars (← getMainTarget))
      let mut fids : Array FVarId := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if !(ty.isForall && !ty.isArrow) && check ty then
          fids := fids.push decl.fvarId
      return (tgtM, fids)
    if emodTargets.1 || !emodTargets.2.isEmpty then
      let savedEm ← Tactic.saveState
      let hbEm ← IO.getNumHeartbeats
      let _ ← tryCatchRuntimeEx (withoutRecover do
        withTheReader Core.Context (fun ctx =>
          { ctx with initHeartbeats := hbEm, maxHeartbeats := 2000 * 1000 }) do
          let g ← getMainGoal
          let ctx ← g.withContext do
            let mut st : SimpTheorems := {}
            st ← st.addConst ``Vermilion.emod_of_ne_zero
            st ← st.addConst ``Vermilion.emod_emod_of_le
            Simp.mkContext { failIfUnchanged := false } #[st]
          let disch (e : Expr) : SimpM (Option Expr) := do
            let mvar ← mkFreshExprSyntheticOpaqueMVar e
            let ok ← tryCatchRuntimeEx (fastOmegaCloseGoal mvar.mvarId! 1200)
              (fun _ => pure false)
            if ok then return some (← instantiateMVars mvar) else return none
          match (← simpGoal g ctx (discharge? := some disch)
            (simplifyTarget := emodTargets.1) (fvarIdsToSimp := emodTargets.2)).1 with
          | none => replaceMainGoal []
          | some (_, g') => replaceMainGoal [g'])
        (fun _ => do savedEm.restore)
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
    -- Fast syntactic exact-match closer + fail-fast conjunct loop!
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
        continue
      evalTactic (← `(tactic|
        first
          | vrml_rfl
          | vrml_fast_omega
          | omega
          | (try intros; first | vrml_rfl | vrml_fast_omega | omega | assumption)
          | assumption
          | tauto))
      unless (← getUnsolvedGoals).isEmpty do
        throwError "runFastSplitIfs: branch left open"
  setGoals []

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
  let pruneAccSet : Std.HashSet Name := accNames.foldl (init := {}) fun s n => s.insert n
  let runPruneOne : TacticM Unit := do
    let g ← getMainGoal
    let toSimp ← g.withContext do
      let mut ids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          let isUniv := ty.isForall && !ty.isArrow
          let rel :=
            if isUniv then
              ty.containsConst fun n => pruneAccSet.contains n || n == ``ite || n == ``dite
            else
              ty.containsConst fun n =>
                pruneAccSet.contains n || n == ``ite || n == ``dite ||
                n == ``True || n == ``False || n == ``Not || n == ``Iff || n == ``Or
          if rel then
            ids := ids.push decl.fvarId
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
              if !bClosed then throwError "negOk branch open"
            setGoals []
            return
          throwError "negOk did not close")
        if negOk.isSome && (← getUnsolvedGoals).isEmpty then continue
        evalTactic (← `(tactic|
          first
            | (intros; first | vrml_fast_omega | omega | assumption | (split_ifs at * <;> first | vrml_fast_omega | omega | grind) | tauto)
            | tauto
            | grind))
        unless (← getUnsolvedGoals).isEmpty do
          throwError "vrml_datatype_cases: branch left open"
  setGoals []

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
    let ok ← tryFastOmega (maxHb := 1500)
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
          let r ← tryTactic? (evalTactic (← `(tactic| first | vrml_rfl | vrml_fast_omega)))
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
    let r ← tryTactic? (evalTactic (← `(tactic| first | vrml_rfl | vrml_fast_omega)))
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
      let rec findHypProof (fuel : Nat) (p : Expr) : Option Expr :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          let p := p.cleanupAnnotations
          if p.isConstOf ``True then some (mkConst ``True.intro)
          else if let some (_, pFid) := hyps.find? (·.1 == p) then some (mkFVar pFid)
          else
            match p.getAppFnArgs with
            | (``And, #[a, b]) =>
              match findHypProof fuel a, findHypProof fuel b with
              | some pa, some pb => some (mkApp4 (mkConst ``And.intro) a b pa pb)
              | _, _ => none
            | _ => none
      let mut out : Array (Expr × Expr) := #[]
      for (ty, fid) in hyps.reverse do
        if out.size ≥ 128 then break
        match ty.getAppFnArgs with
        | (``Iff, #[a, b]) =>
          let a := a.cleanupAnnotations
          let b := b.cleanupAnnotations
          if let some aPrf := findHypProof 8 a then
            unless hyps.any (·.1 == b) || out.any (·.1 == b) do
              out := out.push (b, mkApp4 (mkConst ``Iff.mp) a b (mkFVar fid) aPrf)
          if let some bPrf := findHypProof 8 b then
            unless hyps.any (·.1 == a) || out.any (·.1 == a) do
              out := out.push (a, mkApp4 (mkConst ``Iff.mpr) a b (mkFVar fid) bPrf)
          let notA := mkApp (mkConst ``Not) a
          let notB := mkApp (mkConst ``Not) b
          if let some naPrf := findHypProof 8 notA then
            unless hyps.any (·.1 == notB) || out.any (·.1 == notB) do
              let prf := mkLambda `_hb .default b
                (mkApp naPrf (mkApp4 (mkConst ``Iff.mpr) a b (mkFVar fid) (mkBVar 0)))
              out := out.push (notB, prf)
          if let some nbPrf := findHypProof 8 notB then
            unless hyps.any (·.1 == notA) || out.any (·.1 == notA) do
              let prf := mkLambda `_ha .default a
                (mkApp nbPrf (mkApp4 (mkConst ``Iff.mp) a b (mkFVar fid) (mkBVar 0)))
              out := out.push (notA, prf)
        | _ =>
          if ty.isArrow then
            let dom := ty.bindingDomain!.cleanupAnnotations
            let body := ty.bindingBody!.cleanupAnnotations
            if body.isConstOf ``False then continue
            if let some dPrf := findHypProof 8 dom then
              let bodyNorm := body.headBeta.cleanupAnnotations
              unless hyps.any (·.1 == bodyNorm) || out.any (·.1 == bodyNorm) do
                out := out.push (bodyNorm, mkApp (mkFVar fid) dPrf)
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
  let simpTargetedAcc (names : Array Name) (withBool : Bool) : TacticM Unit := do
    if (← getUnsolvedGoals).isEmpty || names.isEmpty then return
    let g ← getMainGoal
    let nameSet : Std.HashSet Name := names.foldl (init := {}) fun s n => s.insert n
    let isRel (e : Expr) : Bool :=
      e.containsConst fun n =>
        nameSet.contains n || n == ``ite || n == ``dite ||
        (withBool && (n == ``True || n == ``False || n == ``Not))
    let (ctx, toSimp, simpTgt) ← g.withContext do
      let mut st : SimpTheorems ← addAccessorLemmas {} names
      let baseConsts : Array Name :=
        if withBool then
          #[``if_pos, ``if_neg, ``dif_pos, ``dif_neg,
            ``false_implies, ``true_implies, ``and_true, ``true_and,
            ``and_false, ``false_and, ``not_false_eq_true, ``not_true_eq_false, ``not_not]
        else
          #[``if_pos, ``if_neg, ``dif_pos, ``dif_neg]
      for c in baseConsts do st ← st.addConst c
      let mut fids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          if isRel ty then fids := fids.push decl.fvarId
      let stgt := isRel (← instantiateMVars (← g.getType)).cleanupAnnotations
      return (← Simp.mkContext { failIfUnchanged := false } #[st], fids, stgt)
    if !simpTgt && toSimp.isEmpty then return
    let outerCtx ← readThe Core.Context
    let hb ← IO.getNumHeartbeats
    let capHb : Nat :=
      if outerCtx.maxHeartbeats == 0 then 6000 * 1000
      else
        let used := hb - outerCtx.initHeartbeats
        if used >= outerCtx.maxHeartbeats then 0
        else min (6000 * 1000) (outerCtx.maxHeartbeats - used)
    if capHb == 0 then return
    let saved ← Tactic.saveState
    let _ ← tryCatchRuntimeEx (withoutRecover do
      withTheReader Core.Context (fun c =>
        { c with initHeartbeats := hb, maxHeartbeats := capHb }) do
        match (← simpGoal g ctx (simplifyTarget := simpTgt) (fvarIdsToSimp := toSimp)).1 with
        | none => replaceMainGoal []
        | some (_, g') => replaceMainGoal [g']
        pure true)
      (fun _ => do saved.restore; pure false)
  if !accNames.isEmpty && doSeqSimp then
    qsSimpSeq (extraLemmas := accNames)
  else if !accNames.isEmpty then
    simpTargetedAcc accNames true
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
      simpTargetedAcc accPost false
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
  evalTactic (← `(tactic| all_goals try first | vrml_rfl | vrml_fast_omega | (left; constructor <;> vrml_fast_omega)))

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
  let emodModTargets ← (← getMainGoal).withContext do
    let check (e : Expr) : Bool :=
      e.containsConst (· == ``Vermilion.emod) && e.containsConst (· == ``HMod.hMod)
    let tgtM := check (← instantiateMVars (← getMainTarget))
    let mut fids : Array FVarId := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if !(ty.isForall && !ty.isArrow) && check ty then
        fids := fids.push decl.fvarId
    return (tgtM, fids)
  if emodModTargets.1 || !emodModTargets.2.isEmpty then
    let savedEm ← Tactic.saveState
    let hbEm ← IO.getNumHeartbeats
    let _ ← tryCatchRuntimeEx (withoutRecover do
      withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := hbEm, maxHeartbeats := 2000 * 1000 }) do
        let g ← getMainGoal
        let ctx ← g.withContext do
          let mut st : SimpTheorems := {}
          st ← st.addConst ``Vermilion.vrml_emod_mod_of_le
          Simp.mkContext { failIfUnchanged := false } #[st]
        let disch (e : Expr) : SimpM (Option Expr) := do
          let mvar ← mkFreshExprSyntheticOpaqueMVar e
          let ok ← tryCatchRuntimeEx (fastOmegaCloseGoal mvar.mvarId! 1500)
            (fun _ => pure false)
          if ok then return some (← instantiateMVars mvar) else return none
        match (← simpGoal g ctx (discharge? := some disch)
          (simplifyTarget := emodModTargets.1) (fvarIdsToSimp := emodModTargets.2)).1 with
        | none => replaceMainGoal []
        | some (_, g') => replaceMainGoal [g'])
      (fun _ => do savedEm.restore)
    if (← getUnsolvedGoals).isEmpty then return
  if ← tryQuickClose then return
  -- Instantiate non-`Seq`-guarded 1-var quantifiers (e.g. `∀ x, inUnsignedRange 64 x → (A ↔ B)`)
  -- and run `fireExactHypMP` BEFORE `g.cases` unpacks (and destroys) `∃` hypotheses!
  -- Cap failed `qsTryProve` attempts on large contexts (`≥ 85` decls) so giant walk
  -- contexts with 35+ local `Int` vars cannot burn 10s+ before reaching the main loop.
  let qsLargeCtx : Bool ← (← getMainGoal).withContext do return decide ((← getLCtx).decls.size ≥ 85)
  let (preIntVars, _, _, _, preQ1Guarded, _, _, _) ← qsScanCtx
  let mut preAdded := false
  let mut preIdx : Nat := 0
  let mut preTries : Nat := 0
  for (fid, guards, body) in preQ1Guarded do
    if preIdx ≥ 8 || (qsLargeCtx && preTries ≥ 32) || (← getUnsolvedGoals).isEmpty then break
    if guards.size == 1 && (extractGuardSeq guards[0]!).isNone then
      for v in preIntVars do
        if preIdx ≥ 8 || (qsLargeCtx && preTries ≥ 32) then break
        preTries := preTries + 1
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
  -- Finite small-domain `interval_cases` fast path: if the goal mentions
  -- `Seq.index _ v` (e.g. concrete `R5_BOOT_LAYOUT` / `R5_COMPOSED_BOOT_LAYOUT`
  -- with 5–6 intervals) and `v : Int` is bounded by `0 ≤ v` and `v < K` (or
  -- `v < w < K`) for a small concrete integer `K ≤ 8`, enumerate the concrete
  -- values via `interval_cases` and close each case with `simp_all` + `omega`.
  let smallDomainVars ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    let mut loZero : Array FVarId := #[]
    let mut hiLit : Array (FVarId × Int) := #[]
    let mut ltPairs : Array (FVarId × FVarId) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``LE.le, #[t, _, l, r]) =>
        if t.cleanupAnnotations.isConstOf ``Int && l.cleanupAnnotations.int? == some 0 then
          if let .fvar fv := r.cleanupAnnotations then
            unless loZero.contains fv do loZero := loZero.push fv
      | (``LT.lt, #[t, _, l, r]) =>
        if t.cleanupAnnotations.isConstOf ``Int then
          if let .fvar fv := l.cleanupAnnotations then
            if let some kv := r.cleanupAnnotations.int? then
              if kv > 0 && kv ≤ 8 then
                hiLit := hiLit.push (fv, kv)
            else if let .fvar fv2 := r.cleanupAnnotations then
              ltPairs := ltPairs.push (fv, fv2)
      | _ => pure ()
    -- Propagate `0 ≤ a`, `a < b`, `b < K` => `a` and `b` are both in `[0, K)`!
    for (a, b) in ltPairs do
      if loZero.contains a then
        unless loZero.contains b do loZero := loZero.push b
      if let some (_, kv) := hiLit.find? (·.1 == b) then
        unless hiLit.any (·.1 == a) do hiLit := hiLit.push (a, kv)
    let mut out : Array FVarId := #[]
    for (fv, _) in hiLit do
      if loZero.contains fv && tgt.containsFVar fv && out.size < 2 then
        out := out.push fv
    return out
  if !smallDomainVars.isEmpty then
    let savedDom ← Tactic.saveState
    let okDom ← tryCatchRuntimeEx (withoutRecover do
      for fv in smallDomainVars do
        let curGs ← getGoals
        let mut nxtGs : List MVarId := []
        for cg in curGs do
          setGoals [cg]
          let hIdent? ← cg.withContext do
            match (← getLCtx).find? fv with
            | some d => return some (mkIdent d.userName)
            | none => return none
          if let some idStx := hIdent? then
            evalTactic (← `(tactic| interval_cases $idStx:ident))
          nxtGs := nxtGs ++ (← getGoals)
        setGoals nxtGs
      for cg in (← getGoals) do
        setGoals [cg]
        evalTactic (← `(tactic|
          (try simp_all only [Vermilion.Seq.index_push_same, Vermilion.Seq.index_push_other,
            Vermilion.Seq.len_push, Vermilion.Seq.len_empty, Vermilion.emod_of_ne_zero,
            Int.reduceMod, Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv,
            and_true, true_and, or_true, true_or];
           first | omega | (norm_num; done) | (simp_all; first | omega | vrml_eval_bits))))
        unless (← getUnsolvedGoals).isEmpty do
          return false
      setGoals []
      return true)
      (fun _ => pure false)
    if okDom && (← getUnsolvedGoals).isEmpty then return
    savedDom.restore
  -- Early existential witness search (before expensive O(n²) quantifier
  -- saturation!) whenever target is `∃`, using occurring `seqIdxs` + `intVars`
  -- (plus small concrete literals `0..7` when body is a small bounded interval).
  let tgtNow ← (← getMainGoal).withContext do
    return (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if tgtNow.isAppOf ``Exists then
    let (eIntVars, eSeqIdxs, _, _, _, _, _, _) ← qsScanCtx
    let mut eCands : Array Expr := eSeqIdxs
    for v in eIntVars do
      if eCands.size < 16 && !eCands.any (· == v) then eCands := eCands.push v
    let hasConcreteSeq := tgtNow.containsConst (· == ``Vermilion.Seq.push)
    let eCandsInit :=
      if hasConcreteSeq then
        (List.range 8).foldl (init := eCands) fun acc k =>
          let ke := mkIntLit k
          if acc.size < 24 && !acc.any (· == ke) then acc.push ke else acc
      else eCands
    if ← qsTryExistsWitness eCandsInit then return
    -- If context has a finite disjunction (`A0 ∨ A1 ∨ ... ∨ Ak`), split it and
    -- find a witness per disjunct (e.g. `spec_is_r5_required_exec_va → spec_va_in_layout_exec`).
    if hasConcreteSeq then
      let hasDisjHyp ← (← getMainGoal).withContext do
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          if (← instantiateMVars decl.type).cleanupAnnotations.isAppOf ``Or then
            return true
        return false
      if hasDisjHyp then
        let savedDisj ← Tactic.saveState
        let okDisj ← tryCatchRuntimeEx (withoutRecover do
          evalTactic (← `(tactic| casesm* _ ∨ _))
          let dgs ← getGoals
          if dgs.length > 10 then return false
          for dg in dgs do
            setGoals [dg]
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            if !(← qsTryExistsWitness eCandsInit) then
              return false
          setGoals []
          return true)
          (fun _ => pure false)
        if okDisj && (← getUnsolvedGoals).isEmpty then return
        savedDisj.restore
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
    let mut typeTries : Nat := 0
    for (fid, guard, body) in q1TypeInv do
      for t in seqIdxs do
        if typeBudget == 0 || (qsLargeCtx && typeTries ≥ 16) then break
        typeTries := typeTries + 1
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
    let mut g2Tries : Nat := 0
    for (fid, guards, body) in q1Guarded do
      if guards.size < 2 || (qsLargeCtx && g2Tries ≥ 12) then continue
      for t in goalIntTerms do
        if budget == 0 || (qsLargeCtx && g2Tries ≥ 12) then break
        g2Tries := g2Tries + 1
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
      -- Pure depth-first fail-fast over level-1 and level-2 branches: if ANY
      -- branch fails to close, abort immediately without simplifying or solving
      -- sibling branches!
      let lvl1Goals ← getGoals
      for sg in lvl1Goals do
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
            if (← getUnsolvedGoals).isEmpty then continue
            if ← tryFastOmega then continue
            qsFinishBranch
            if !(← getUnsolvedGoals).isEmpty then
              return false
        else
          for og in (← getGoals) do
            setGoals [og]
            if ← tryFastOmega then continue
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
  let hasCFAndLarge : Bool ← (← getMainGoal).withContext do
    if (← getLCtx).decls.size < 85 then return false
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).containsConst (fun n => match n with
          | .str _ s => s == "ControlFlow" || s == "is_Break" || s == "is_Continue"
          | _ => false) then
        return true
    return false
  do
    let limR := (if hasCFAndLarge then 3000 else 6000) * 1000
    let outerCtx ← readThe Core.Context
    let hb ← IO.getNumHeartbeats
    let capHb : Nat :=
      if outerCtx.maxHeartbeats == 0 then limR
      else
        let used := hb - outerCtx.initHeartbeats
        if used >= outerCtx.maxHeartbeats then 0
        else min limR (outerCtx.maxHeartbeats - used)
    if capHb > 0 then
      let savedR ← Tactic.saveState
      let _ ← tryCatchRuntimeEx (withoutRecover do
        withTheReader Core.Context (fun c =>
          { c with initHeartbeats := hb, maxHeartbeats := capHb }) do
          let _ ← reduceIteAccessors
          pure true)
        (fun _ => do savedR.restore; pure false)
  if (← getUnsolvedGoals).isEmpty then return
  let _ ← normalizeImpFalse
  evalTactic (← `(tactic| try casesm* _ ∧ _))
  injectSeqLenNonneg
  do
    let declCnt ← (← getMainGoal).withContext do return (← getLCtx).decls.size
    let lim := (if hasCFAndLarge then 3000 else if declCnt ≥ 140 then 6000 else 15000) * 1000
    let outerCtx ← readThe Core.Context
    let hb ← IO.getNumHeartbeats
    let capHb : Nat :=
      if outerCtx.maxHeartbeats == 0 then lim
      else
        let used := hb - outerCtx.initHeartbeats
        if used >= outerCtx.maxHeartbeats then 0
        else min lim (outerCtx.maxHeartbeats - used)
    if capHb > 0 then
      let savedC ← Tactic.saveState
      let _ ← tryCatchRuntimeEx (withoutRecover do
        withTheReader Core.Context (fun c =>
          { c with initHeartbeats := hb, maxHeartbeats := capHb }) do
          collapseInRangeEmods (allowOmega := true)
          pure true)
        (fun _ => do savedC.restore; pure false)
  if (← getUnsolvedGoals).isEmpty then return
  do
    let gPre ← getMainGoal
    let (preSimpCtx, preFids) ← gPre.withContext do
      let mut st : SimpTheorems := {}
      for c in #[``Int.sub_add_cancel, ``Int.add_sub_cancel,
                 ``Int.add_zero, ``Int.zero_add, ``Int.sub_zero,
                 ``Vermilion.add_one_add_one,
                 ``and_true, ``true_and, ``not_not, ``true_implies] do
        st ← st.addConst c
      let mut fids : Array FVarId := #[]
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          if exprSmallEnough ty 4000 &&
             ty.containsConst (fun n => n == ``HAdd.hAdd || n == ``HSub.hSub ||
               n == ``True || n == ``Not) then
            fids := fids.push decl.fvarId
      return (← Simp.mkContext { failIfUnchanged := false } #[st], fids)
    let outerCtx ← readThe Core.Context
    let hb ← IO.getNumHeartbeats
    let capHb : Nat :=
      if outerCtx.maxHeartbeats == 0 then 6000 * 1000
      else
        let used := hb - outerCtx.initHeartbeats
        if used >= outerCtx.maxHeartbeats then 0
        else min (6000 * 1000) (outerCtx.maxHeartbeats - used)
    if capHb > 0 then
      let savedPre ← Tactic.saveState
      let _ ← tryCatchRuntimeEx (withoutRecover do
        withTheReader Core.Context (fun c =>
          { c with initHeartbeats := hb, maxHeartbeats := capHb }) do
          match (← simpGoal gPre preSimpCtx (simplifyTarget := true) (fvarIdsToSimp := preFids)).1 with
          | none => replaceMainGoal []
          | some (_, g') => replaceMainGoal [g']
          pure true)
        (fun _ => do savedPre.restore; pure false)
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
  for g in goals do
    setGoals [g]
    runQuantSaturateOne
    unless (← getUnsolvedGoals).isEmpty do
      throwError "vrml_quant_saturate: subgoal remains"
  setGoals []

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
    evalTactic (← `(tactic| all_goals first | vrml_rfl | vrml_fast_omega | (left; constructor <;> vrml_fast_omega) | omega | assumption))
    unless (← getUnsolvedGoals).isEmpty do
      throwError "fast simp_disch_omega left goals")
  if fastOk.isSome && (← getUnsolvedGoals).isEmpty then return
  let outerCtx ← readThe Core.Context
  let hb ← IO.getNumHeartbeats
  let capHb : Nat :=
    if outerCtx.maxHeartbeats == 0 then 2500 * 1000
    else
      let used := hb - outerCtx.initHeartbeats
      if used >= outerCtx.maxHeartbeats then 0
      else min (2500 * 1000) (outerCtx.maxHeartbeats - used)
  if capHb > 0 then
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := hb, maxHeartbeats := capHb }) do
      evalTactic (← `(tactic|
        ((try simp (disch := vrml_fast_omega) [Vermilion.emod_emod_of_le, *]); (try first | vrml_fast_omega | omega))))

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
        let ok ← tryTactic? (evalTactic (← `(tactic| first | vrml_rfl | assumption | vrml_fast_omega)))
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
        evalTactic (← `(tactic| all_goals first | vrml_rfl | assumption | contradiction | simp_all))
      return (← getUnsolvedGoals).isEmpty)
      (fun _ => do savedG.restore; return false)
    if !closed then
      savedG.restore
      rem := rem ++ [g]
  setGoals rem
  unless (← getUnsolvedGoals).isEmpty do
    throwError "bitvec_bitwise: goals remain"

private theorem vrml_ediv_mul_eq {x a b : Int} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    x / (a * b) = (x / a) / b := by
  cases x with
  | ofNat xn =>
    cases a with
    | ofNat an =>
      cases b with
      | ofNat bn =>
        change ((xn / (an * bn) : Nat) : Int) = (((xn / an) / bn : Nat) : Int)
        exact congrArg Int.ofNat (Nat.div_div_eq_div_mul xn an bn).symm
      | negSucc _ => omega
    | negSucc _ => omega
  | negSucc _ => omega

private theorem vrml_ediv_decomp_of_mul (x a b ab : Int)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hab : ab = a * b) :
    x / a = (x / ab) * b + (x / a) % b := by
  rw [hab, vrml_ediv_mul_eq hx ha hb]
  have h1 := Int.emod_add_mul_ediv (x / a) b
  rw [Int.mul_comm] at h1
  omega

private theorem vrml_ediv_add_of_mod_zero (a b d : Int)
    (_hd : 0 < d) (hmod : a % d = 0) (hb0 : 0 ≤ b) (hbd : b < d) :
    (a + b) / d = a / d := by
  have hdvd : d ∣ a := Int.dvd_of_emod_eq_zero hmod
  rw [Int.add_ediv_of_dvd_left hdvd, Int.ediv_eq_zero_of_lt hb0 hbd, Int.add_zero]

private theorem vrml_ediv_add_of_mod_zero_mul (a b d1 d2 q : Int)
    (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hd1 : 0 < d1) (hq : 0 < q) (hd2 : d2 = d1 * q)
    (hmod : a % d1 = 0) (hbd : b < d1) :
    (a + b) / d2 = a / d2 := by
  rw [hd2, vrml_ediv_mul_eq (by omega) hd1 hq, vrml_ediv_mul_eq ha hd1 hq,
      vrml_ediv_add_of_mod_zero a b d1 hd1 hmod hb0 hbd]

private theorem vrml_emod_mul_decomp (x d1 q d2 : Int)
    (hx : 0 ≤ x) (hd1 : 0 < d1) (hq : 0 < q) (hd2 : d2 = d1 * q) :
    x % d2 = ((x / d1) % q) * d1 + x % d1 := by
  have h1 := vrml_ediv_decomp_of_mul x d1 q d2 hx hd1 hq hd2
  have h2 := Int.emod_add_mul_ediv x d1
  have h3 := Int.emod_add_mul_ediv x d2
  rw [h1, Int.mul_add, ← Int.mul_assoc, Int.mul_comm d1 (x / d2), Int.mul_assoc (x / d2) d1 q,
      ← hd2, Int.mul_comm (x / d2) d2, Int.mul_comm d1 ((x / d1) % q)] at h2
  omega

private theorem vrml_seq_eq_empty_of_len_zero {α : Type} {s : Vermilion.Seq α}
    (h : Vermilion.Seq.len s = 0) : s = Vermilion.Seq.empty := by
  cases s with
  | nil => rfl
  | cons _ _ => simp [Vermilion.Seq.len] at h; omega

open Lean Meta Elab Tactic in
/-- Pure kernel-checked bit-field / shift-and-mask arithmetic rung
(`bitvec_arith`): reduces known `if` guards (e.g. `spec_pml4_va_prefix`),
rewrites contiguous bitmask extractions (`Bits.band w x mask` for any
`mask = 2^hi - 2^lo`), literal right/left shifts (`shr_eq_div`, `shl_eq_mul`,
`shl_eq_mul_mod`), and disjoint bit-range OR assemblies into linear integer
arithmetic and closes via `omega`. Zero `bv_decide`, zero custom axioms. -/
private def runBitvecArithOne : TacticM Unit := do
  let hasBitArith (e : Expr) : Bool :=
    e.containsConst (fun n =>
      n == ``Vermilion.Bits.band || n == ``Vermilion.Bits.bor ||
      n == ``Vermilion.Bits.shl || n == ``Vermilion.Bits.shr)
  -- O(1) guard: skip immediately if target has neither `Bits.*` nor a numeric/eq shape
  -- (prevents burning 1-2s per non-bitvec goal on `walk_*` / `scan_pt_note_stream`).
  let (tgtHasBit, hasBitIteTgt, bitIteFids) ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    let tb := hasBitArith tgt
    let isIte (e : Expr) : Bool := e.containsConst (fun n => n == ``ite || n == ``dite)
    let ti := tb && isIte tgt
    let mut fids : Array FVarId := #[]
    let lctx ← getLCtx
    let smallCtx := lctx.decls.size ≤ 35
    if tb || smallCtx then
      for decl in lctx do
        unless decl.isImplementationDetail do
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          if isIte ty && exprSmallEnough ty 600 && (tb || ty.isAppOf ``Eq) then
            fids := fids.push decl.fvarId
    return (tb, ti, fids)
  -- Only reduce `if c then a else b` (such as `spec_pml4_va_prefix`'s `if i4 < 256`)
  -- inside target / small bitvec-containing hyps!
  if hasBitIteTgt || !bitIteFids.isEmpty then
    let g0 ← getMainGoal
    let ctx ← g0.withContext do
      let mut st : SimpTheorems := {}
      for c in #[``if_pos, ``if_neg, ``dif_pos, ``dif_neg] do
        st ← st.addConst c
      Simp.mkContext { failIfUnchanged := false } #[st]
    let disch : Simp.Discharge := fun prop => do
      let m ← mkFreshExprMVar prop
      if ← fastOmegaCloseGoal m.mvarId! (maxHb := 1000) then
        let prf ← instantiateMVars m
        if prf.hasMVar then pure none else pure (some prf)
      else pure none
    match (← simpGoal g0 ctx (discharge? := some disch) (simplifyTarget := hasBitIteTgt)
        (fvarIdsToSimp := bitIteFids)).1 with
    | none => replaceMainGoal []; return
    | some (_, g') => replaceMainGoal [g']
    if (← getUnsolvedGoals).isEmpty then return
  -- If target itself has no `Bits.*` and isn't a small numeric/equality/conjunction goal, abort O(1).
  if !tgtHasBit then
    let okTgt ← (← getMainGoal).withContext do
      let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
      let rec isArithShape (fuel : Nat) (e : Expr) : Bool :=
        match fuel with
        | 0 => false
        | fuel + 1 =>
          let e := e.cleanupAnnotations
          if e.isConstOf ``False then true
          else if e.isArrow then isArithShape fuel e.bindingBody!
          else match e.getAppFnArgs with
            | (``And, #[a, b]) => isArithShape fuel a || isArithShape fuel b
            | (``LE.le, _) | (``LT.lt, _) | (``GE.ge, _) | (``GT.gt, _)
            | (``Eq, _) | (``Ne, _) => true
            | (``Not, #[a]) => isArithShape fuel a
            | _ => false
      return isArithShape 6 tgt
    if !okTgt then
      throwError "bitvec_arith: non-numeric target without Bits.*"
  let parseNatLit (e : Expr) : Option Nat :=
    let e := e.cleanupAnnotations
    match e.nat? with
    | some n => some n
    | none =>
      match e.getAppFnArgs with
      | (``OfNat.ofNat, #[_, nE, _]) => nE.rawNatLit?
      | _ => none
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
  let okPreEuclid ← tryTactic? (evalTactic (← `(tactic| first | omega | grind)))
  if okPreEuclid.isSome && (← getUnsolvedGoals).isEmpty then return
  -- Simplify `Vermilion.emod _ c` with nonzero constant `c` to `%` before Euclidean chain + `omega`.
  let hasEmod ← (← getMainGoal).withContext do
    if (← instantiateMVars (← getMainTarget)).containsConst (· == ``Vermilion.emod) then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).containsConst (· == ``Vermilion.emod) then return true
    return false
  if hasEmod then
    evalTactic (← `(tactic| try simp (disch := vrml_side_omega) only [Vermilion.emod_of_ne_zero] at *))
    if (← getUnsolvedGoals).isEmpty then return
  -- General Euclidean division chain decomposition for multi-divisor bitfield
  -- extractions (`x / d₁, x / d₂, ...` where `d_i ∣ d_{i+1}`): asserts
  -- `x / d_i = (x / d_{i+1}) * (d_{i+1}/d_i) + (x / d_i) % (d_{i+1}/d_i)` and
  -- alignment-preserving `(a + b) / d = a / d` when `a % d₀ = 0 ∧ 0 ≤ b < d₀`,
  -- turning multi-level shift-and-mask proofs into linear integer arithmetic for `omega`.
  let divGroups ← (← getMainGoal).withContext do
    let mut roots : Array Expr := #[(← instantiateMVars (← getMainTarget)).cleanupAnnotations]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        roots := roots.push (← instantiateMVars decl.type).cleanupAnnotations
    let mut pairs : Array (Expr × Nat × Expr) := #[]
    let mut modAligns : Array (Expr × Nat × Expr) := #[]
    let mut st := roots
    let mut steps : Nat := 0
    while st.size > 0 && steps < 8000 do
      steps := steps + 1
      let e := st.back!.cleanupAnnotations
      st := st.pop
      if !e.hasLooseBVars then
        match e.getAppFnArgs with
        | (``HDiv.hDiv, #[_, _, _, _, xE, dE]) =>
          if let some d := parseNatLit dE then
            if d > 1 then
              let xc := xE.cleanupAnnotations
              unless pairs.any (fun (x', d', _) => x' == xc && d' == d) do
                pairs := pairs.push (xc, d, dE.cleanupAnnotations)
        | (``HMod.hMod, #[_, _, _, _, xE, dE]) =>
          if let some d := parseNatLit dE then
            if d > 1 && d ≤ 4194304 then
              let xc := xE.cleanupAnnotations
              unless modAligns.any (fun (x', d', _) => x' == xc && d' == d) do
                modAligns := modAligns.push (xc, d, dE.cleanupAnnotations)
        | _ => pure ()
      match e with
      | .app f a => st := (st.push f).push a
      | .letE _ t v b _ => st := ((st.push t).push v).push b
      | .mdata _ b | .proj _ _ b => st := st.push b
      | _ => pure ()
    -- Group divisors by base expression `x`
    let mut groups : Array (Expr × Array (Nat × Expr)) := #[]
    for (x, d, dE) in pairs do
      let mut found := false
      for i in [:groups.size] do
        if groups[i]!.1 == x then
          let ds := groups[i]!.2
          groups := groups.set! i (x, ds.push (d, dE))
          found := true
          break
      if !found then
        groups := groups.push (x, #[(d, dE)])
    return (groups, modAligns)
  let (groups, modAligns) := divGroups
  let mut euclidIdx : Nat := 0
  for (x, rawDivs) in groups do
    if rawDivs.size ≥ 2 then
      let divs := rawDivs.qsort (fun a b => a.1 < b.1)
      let zeroInt ← (← getMainGoal).withContext do
        mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none]
      let hxTy ← (← getMainGoal).withContext do mkAppM ``LE.le #[zeroInt, x]
      if let some hxPrf ← proveArith hxTy then
        for i in [:divs.size - 1] do
          let (d1, d1E) := divs[i]!
          let (d2, d2E) := divs[i + 1]!
          if d2 % d1 == 0 && d2 > d1 then
            let q := d2 / d1
            let curG ← getMainGoal
            let qE ← curG.withContext do
              mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit q), none]
            let (hd1Ty, hqTy, habTy) ← curG.withContext do
              pure (← mkAppM ``LT.lt #[zeroInt, d1E],
                    ← mkAppM ``LT.lt #[zeroInt, qE],
                    ← mkEq d2E (← mkAppM ``HMul.hMul #[d1E, qE]))
            if let (some hd1, some hq, some hab) :=
                (← proveArith hd1Ty, ← proveArith hqTy, ← proveArith habTy) then
              let prf? ← curG.withContext do
                try
                  let p ← mkAppOptM ``vrml_ediv_decomp_of_mul
                    #[some x, some d1E, some qE, some d2E, some hxPrf, some hd1, some hq, some hab]
                  let ty ← inferType p
                  return some (ty, p)
                catch _ => return none
              if let some (ty, p) := prf? then
                let g' ← curG.assert (Name.mkSimple s!"_vrml_ediv_{euclidIdx}") ty p
                let (_, g'') ← g'.intro1
                replaceMainGoal [g'']
                euclidIdx := euclidIdx + 1
    -- Alignment-preserving `(a + b) / d = a / d` for `x = a + b` with `a % d₀ = 0 ∧ 0 ≤ b < d₀`
    match x.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, aE, bE]) =>
      let aC := aE.cleanupAnnotations
      let bC := bE.cleanupAnnotations
      for (mX, d0, d0E) in modAligns do
        if mX != aC then continue
        let curG ← getMainGoal
        let (zeroInt, haTy, hb0Ty, hbdTy, hmodTy, hd0Ty) ← curG.withContext do
          let z ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none]
          pure (z,
                ← mkAppM ``LE.le #[z, aC],
                ← mkAppM ``LE.le #[z, bC],
                ← mkAppM ``LT.lt #[bC, d0E],
                ← mkEq (← mkAppM ``HMod.hMod #[aC, d0E]) z,
                ← mkAppM ``LT.lt #[z, d0E])
        let some hmod ← proveArith hmodTy | continue
        let some hbd ← proveArith hbdTy | continue
        let some hb0 ← proveArith hb0Ty | continue
        let some ha ← proveArith haTy | continue
        let some hd0 ← proveArith hd0Ty | continue
        for (dj, djE) in rawDivs do
          if dj % d0 != 0 then continue
          let curG2 ← getMainGoal
          let prf? ← do
            if dj == d0 then
              curG2.withContext do
                try
                  let p ← mkAppOptM ``vrml_ediv_add_of_mod_zero
                    #[some aC, some bC, some d0E, some hd0, some hmod, some hb0, some hbd]
                  return some (← inferType p, p)
                catch _ => return none
            else
              let q := dj / d0
              let qE ← curG2.withContext do
                mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit q), none]
              let (hqTy, hd2Ty) ← curG2.withContext do
                pure (← mkAppM ``LT.lt #[zeroInt, qE],
                      ← mkEq djE (← mkAppM ``HMul.hMul #[d0E, qE]))
              if let (some hq, some hd2) := (← proveArith hqTy, ← proveArith hd2Ty) then
                curG2.withContext do
                  try
                    let p ← mkAppOptM ``vrml_ediv_add_of_mod_zero_mul
                      #[some aC, some bC, some d0E, some djE, some qE,
                        some ha, some hb0, some hd0, some hq, some hd2, some hmod, some hbd]
                    return some (← inferType p, p)
                  catch _ => return none
              else pure none
          if let some (ty, p) := prf? then
            let g' ← curG2.assert (Name.mkSimple s!"_vrml_ediv_add_{euclidIdx}") ty p
            let (_, g'') ← g'.intro1
            replaceMainGoal [g'']
            euclidIdx := euclidIdx + 1
        break
    | _ => pure ()
  -- Also decompose nested moduli `x % d₂ = ((x / d₁) % q) * d₁ + x % d₁` when `d₁ ∣ d₂`
  for (x1, d1, d1E) in modAligns do
    for (x2, d2, d2E) in modAligns do
      if x1 == x2 && d1 < d2 && d2 % d1 == 0 then
        let q := d2 / d1
        let curG ← getMainGoal
        let (zeroInt, qE) ← curG.withContext do
          pure (← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit 0), none],
                ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit q), none])
        let (hxTy, hd1Ty, hqTy, hd2Ty) ← curG.withContext do
          pure (← mkAppM ``LE.le #[zeroInt, x1],
                ← mkAppM ``LT.lt #[zeroInt, d1E],
                ← mkAppM ``LT.lt #[zeroInt, qE],
                ← mkEq d2E (← mkAppM ``HMul.hMul #[d1E, qE]))
        if let (some hx, some hd1, some hq, some hd2) :=
            (← proveArith hxTy, ← proveArith hd1Ty, ← proveArith hqTy, ← proveArith hd2Ty) then
          let prf? ← curG.withContext do
            try
              let p ← mkAppOptM ``vrml_emod_mul_decomp
                #[some x1, some d1E, some qE, some d2E, some hx, some hd1, some hq, some hd2]
              return some (← inferType p, p)
            catch _ => return none
          if let some (ty, p) := prf? then
            let g' ← curG.assert (Name.mkSimple s!"_vrml_emod_mul_{euclidIdx}") ty p
            let (_, g'') ← g'.intro1
            replaceMainGoal [g'']
            euclidIdx := euclidIdx + 1
  if euclidIdx > 0 then
    collapseInRangeEmods (allowOmega := true)
    if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    ((try simp only [Int.reducePow, Int.reduceToNat, Int.ediv_one, Int.mul_one] at *);
     repeat' apply And.intro;
     all_goals first | vrml_rfl | vrml_fast_omega | omega)))
  unless (← getUnsolvedGoals).isEmpty do
    throwError "bitvec_arith: goals remain"

open Lean Meta Elab Tactic in
elab "vrml_bitvec_arith" : tactic => do
  let hasBitArith (e : Expr) : Bool :=
    e.containsConst (fun n =>
      n == ``Vermilion.Bits.band || n == ``Vermilion.Bits.bor ||
      n == ``Vermilion.Bits.shl || n == ``Vermilion.Bits.shr)
  let anyBits ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    if tgt.isForall && !tgt.isArrow then return false
    if hasBitArith tgt then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if hasBitArith (← instantiateMVars decl.type) then return true
    return false
  if !anyBits then
    throwError "bitvec_arith: no bit-arithmetic operations present"
  evalTactic (← `(tactic| ((try intros); (try casesm* _ ∧ _))))
  if (← getUnsolvedGoals).isEmpty then return
  -- Split up to 1 disjunction hypothesis (e.g. canonical VA `shr 64 va 47 = 0 ∨ shr 64 va 47 = 131071`)
  let disjFid? ← (← getMainGoal).withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if ty.isAppOf ``Or && hasBitArith ty then
        return some decl.fvarId
    return none
  match disjFid? with
  | some fid =>
    let sgs ← (← getMainGoal).cases fid
    for sg in sgs do
      setGoals [sg.mvarId]
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      runBitvecArithOne
    setGoals []
  | none =>
    runBitvecArithOne

open Lean Elab Tactic in
/-- Core ladder runner: tries rungs in order (putting `preferredRung?` first
when provided, e.g. the winning rung from the 32-bit `usizeMod` sibling subgoal
so the 64-bit subgoal skips all previously-failed rungs!) and returns the name
of the winning rung. -/
private def runVrmlLadder (preferredRung? : Option String := none) : TacticM (Option String) := do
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
  -- Zero-regression O(1) structural guards: skip rungs that are mathematically
  -- inapplicable to this goal (saves ~3.5s per failing VC on large units!).
  let (hasAnyBits, hasTgtBits, hasTgtIte, hasAnyIte, hasAnyQuantOrSeq, hasAnyMul, hasAnyCF, hasAnyTryCF, hasAnyIsPred) ← do
    let g0? ← try some <$> getMainGoal catch _ => pure none
    match g0? with
    | none => pure (false, false, false, false, false, false, false, false, false)
    | some g0 => g0.withContext do
      let tgt := (← instantiateMVars (← g0.getType)).cleanupAnnotations
      let isBitConst (n : Name) : Bool := n.toString.startsWith "Vermilion.Bits."
      let isIteConst (n : Name) : Bool := n == ``ite || n == ``dite || n == ``Vermilion.iteP
      let rec hasDepForall (fuel : Nat) (e : Expr) : Bool :=
        match fuel with
        | 0 => false
        | fuel + 1 =>
          let e := e.cleanupAnnotations
          if e.isForall && !e.isArrow then true
          else if e.isArrow then hasDepForall fuel e.bindingDomain! || hasDepForall fuel e.bindingBody!
          else match e.getAppFnArgs with
            | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) =>
              hasDepForall fuel a || hasDepForall fuel b
            | (``Not, #[a]) => hasDepForall fuel a
            | _ => false
      let isQuantOrSeq (e : Expr) : Bool :=
        hasDepForall 8 e ||
        e.containsConst fun n =>
          n == ``Exists || n == ``Iff || n == ``Or || n == ``Vermilion.chooseSpec ||
          n == ``Vermilion.Seq.index || n == ``Vermilion.Seq.len ||
          n == ``Vermilion.Seq.subrange || n == ``Vermilion.Seq.push ||
          n == ``Vermilion.Seq.update
      let tgtFVs := (collectFVars {} tgt).fvarIds
      let mut tgtBits := tgt.containsConst isBitConst
      let mut anyBits := tgtBits
      let tgtIte := tgt.containsConst isIteConst
      let mut anyIte := tgtIte
      let mut anyQS := isQuantOrSeq tgt
      let mut anyMul := tgt.containsConst (· == ``HMul.hMul)
      let isCFConst (n : Name) : Bool := match n with
        | .str _ s => s == "ControlFlow" || s == "is_Break" || s == "is_Continue" ||
                      s == "is_Ok" || s == "is_Err"
        | _ => false
      let isTryCFConst (n : Name) : Bool := match n with
        | .str _ s => s == "ControlFlow" || s == "is_Break" || s == "is_Continue"
        | _ => false
      let isIsPredConst (n : Name) : Bool := match n with
        | .str _ s => s.startsWith "is_"
        | _ => false
      let mut anyCF := tgt.containsConst isCFConst
      let mut anyTryCF := tgt.containsConst isTryCFConst
      let mut anyIsPred := tgt.containsConst isIsPredConst
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if !anyBits && ty.containsConst isBitConst then anyBits := true
        if !tgtBits then
          match ty.getAppFnArgs with
          | (``Eq, #[_, lhs, rhs]) =>
            let lhs := lhs.cleanupAnnotations
            let rhs := rhs.cleanupAnnotations
            let touchesTgt :=
              (match lhs with | .fvar fv => tgtFVs.contains fv | _ => false) ||
              (match rhs with | .fvar fv => tgtFVs.contains fv | _ => false)
            if touchesTgt && (lhs.containsConst isBitConst || rhs.containsConst isBitConst) then
              tgtBits := true
          | _ => pure ()
        if !anyIte && ty.containsConst isIteConst then anyIte := true
        if !anyQS && isQuantOrSeq ty then anyQS := true
        if !anyMul && ty.containsConst (· == ``HMul.hMul) then anyMul := true
        if !anyCF && ty.containsConst isCFConst then anyCF := true
        if !anyTryCF && ty.containsConst isTryCFConst then anyTryCF := true
        if !anyIsPred && ty.containsConst isIsPredConst then anyIsPred := true
      return (anyBits, tgtBits, tgtIte, anyIte, anyQS, anyMul, anyCF, anyTryCF, anyIsPred)
  let skipNlinarith := hypCount ≥ vrmlHypCap || !hasAnyMul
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
  -- Hypothesis-count & ControlFlow aware heartbeat caps: ALL small/medium
  -- contexts (`hypCount < 70`, covering 100% of 3-core, 8-module, and
  -- differential tests) strictly retain full Wave 3 budgets (30k
  -- `datatype_cases`, 20k `split_ifs_hyps`/`scalar_saturate`, full
  -- `saturateBudget` `quant_saturate`, uncapped `smt`) for zero regressions,
  -- while large `hypCount ≥ 70` contexts cap failing-VC saturation and `smt`
  -- preprocessing stalls.
  let effRungBudget := rungBudget
  let slowFallbackBudget :=
    if hypCount ≥ 110 && hasAnyQuantOrSeq then min effRungBudget 1500
    else if hypCount ≥ 85 && hasAnyQuantOrSeq then min effRungBudget 2500
    else effRungBudget
  let heavyMidBudget :=
    if hypCount ≥ 110 && hasAnyQuantOrSeq then min saturateBudget 4000
    else if hypCount ≥ 85 && hasAnyQuantOrSeq then min saturateBudget 6000
    else min saturateBudget 30000
  let splitIfsHypsBudget :=
    if hypCount ≥ 150 && hasAnyQuantOrSeq then min saturateBudget 5000
    else if hypCount ≥ 110 && hasAnyTryCF then min saturateBudget 10000
    else min saturateBudget 20000
  let quantSatBudget :=
    if hypCount ≥ 150 || (hypCount ≥ 110 && hasAnyCF) then min saturateBudget 5000
    else if hypCount ≥ 85 && hasAnyCF then min saturateBudget 10000
    else if hypCount ≥ 85 then min saturateBudget 12000
    else saturateBudget
  -- Guard `smt` against 200k-heartbeat `lean-smt` `whnf` preprocessing stalls
  -- ONLY on large `hypCount ≥ 85` contexts; `hypCount < 85` stays uncapped.
  let skipSmt := hypCount ≥ 85 && hasAnyQuantOrSeq
  let effSmtBudget :=
    if hypCount ≥ 85 then
      if smtBudget == 0 then 15000 else min smtBudget 15000
    else smtBudget
  let splitIfsHypsTac ←
    if hypCount ≥ 85 && hasAnyQuantOrSeq then
      `(tactic| vrml_split_ifs_hyps_fast)
    else
      `(tactic| (
        first
          | vrml_split_ifs_hyps_fast
          | (split_ifs at *
             <;> first
               | omega
               | (simp_all
                  <;> (try simp (disch := vrml_side_omega) only [
                        Vermilion.emod_emod_of_le, Vermilion.emod_eq_self_of_ediv_eq_zero] at *)
                  <;> first | omega | grind))))
  let allRungs : List (String × Nat × Syntax.Tactic) := [
    ("grind", effRungBudget, ← `(tactic| grind)),
    ("omega", effRungBudget, ← `(tactic| first | vrml_fast_omega | omega)),
    ("subst_bits", effRungBudget, ← `(tactic| (subst_vars; vrml_eval_bits))),
    ("bitvec_bitwise", effRungBudget, ← `(tactic| vrml_bitvec_bitwise)),
    ("bitvec_arith",
      (if hypCount ≥ 70 then min saturateBudget 5000
       else if hypCount < 40 then min saturateBudget 25000
       else min saturateBudget 10000),
      ← `(tactic| vrml_bitvec_arith)),
    ("simp_all", effRungBudget, ← `(tactic| simp_all)),
    ("simp_omega", effRungBudget, ← `(tactic| (simp_all; omega))),
    ("simp_disch_omega", slowFallbackBudget,
      ← `(tactic| vrml_simp_disch_omega)),
    ("split_ifs", slowFallbackBudget,
      ← `(tactic| (
        first
          | vrml_split_ifs_fast
          | (intros
             split_ifs
             <;> simp_all
             <;> (try simp (disch := vrml_side_omega) only [
                   Vermilion.emod_emod_of_le, Vermilion.emod_eq_self_of_ediv_eq_zero] at *)
             <;> first | omega | grind)))),
    ("split_ifs_hyps", splitIfsHypsBudget, splitIfsHypsTac),
    ("split_clip_ifs", slowFallbackBudget, ← `(tactic| (
      split_ifs <;> intros <;> simp_all <;> try vrml_side_omega))),
    ("guard_split", slowFallbackBudget, ← `(tactic| vrml_guard_split_nonorm)),
    ("datatype_cases", heavyMidBudget, ← `(tactic| vrml_datatype_cases)),
    ("quant_saturate", quantSatBudget, ← `(tactic| vrml_quant_saturate)),
    ("clip_nlinarith", slowFallbackBudget, ← `(tactic| (
      try intros
      try casesm* _ ∧ _
      repeat' rw [Int.emod_eq_of_lt (by omega) (by omega)]
      try casesm* _ ∧ _
      repeat' apply And.intro
      all_goals nlinarith))),
    ("nlinarith", slowFallbackBudget, ← `(tactic| (
      intros
      casesm* _ ∧ _
      repeat' apply And.intro
      all_goals nlinarith))),
    ("scalar_saturate",
      (if hypCount ≥ 70 then min saturateBudget 3000
       else if saturateBudget ≤ 200000 then min saturateBudget 20000
       else saturateBudget),
      ← `(tactic| vrml_scalar_saturate_nonorm)),
    ("smt", effSmtBudget, smtTactic)
  ]
  let rungs : List (String × Nat × Syntax.Tactic) := allRungs.filter fun (name, _, _) =>
    (!skipNlinarith || (name != "clip_nlinarith" && name != "nlinarith")) &&
    (!skipSmt || name != "smt") &&
    (hasTgtBits || name != "subst_bits") &&
    (hasAnyBits || (name != "bitvec_bitwise" && name != "bitvec_arith")) &&
    (hasTgtIte || name != "split_clip_ifs") &&
    (hasAnyIte || ((hypCount < 85 || hasAnyIsPred) && name == "split_ifs_hyps") || (name != "split_ifs_hyps" && name != "guard_split")) &&
    (hasAnyQuantOrSeq || name != "quant_saturate")
  let hintsPath := opts.get vermilion.rungHints.name vermilion.rungHints.defValue
  let firstChoice? ← match preferredRung? with
    | some w => pure (some w)
    | none =>
      if hintsPath.isEmpty then pure none else do
        let table ← loadRungHints hintsPath
        match ← currentStatementHash? (← Term.getDeclName?) with
        | some hash => pure table[hash]?
        | none => pure none
  let rungs : List (String × Nat × Syntax.Tactic) := match firstChoice? with
    | some winner =>
      match rungs.find? (·.1 == winner) with
      | some rung => rung :: rungs.filter (·.1 != winner)
      | none => rungs
    | none => rungs
  let goal ← try some <$> getMainGoal catch _ => pure none
  let some _ := goal | return none
  let mut failures : List String := []
  let mut simpAllHandled : Bool := false
  for (name, cap, rung) in rungs do
    if name == "simp_omega" && simpAllHandled then
      failures := failures ++ [name]
      continue
    if name == "simp_all" then
      let saved ← Tactic.saveState
      let fusedRes : Option String ← tryCatchRuntimeEx (withoutRecover do
        let hb1 ← IO.getNumHeartbeats
        withTheReader Core.Context (fun ctx =>
          { ctx with initHeartbeats := hb1,
                     maxHeartbeats := if cap > 0 then cap * 1000 else 0 }) do
          evalTactic (← `(tactic| simp_all))
        if (← getUnsolvedGoals).isEmpty then
          return some "simp_all"
        let hb2 ← IO.getNumHeartbeats
        let omegaOk ← tryTactic? (withTheReader Core.Context (fun ctx =>
          { ctx with initHeartbeats := hb2,
                     maxHeartbeats := if cap > 0 then cap * 1000 else 0 }) do
          evalTactic (← `(tactic| omega))
          unless (← getUnsolvedGoals).isEmpty do
            throwError "omega left goals open")
        if omegaOk.isSome && (← getUnsolvedGoals).isEmpty then
          return some "simp_omega"
        saved.restore
        return none)
        (fun _ => do saved.restore; pure none)
      simpAllHandled := true
      match fusedRes with
      | some winName =>
        trace[vrml.ladder] "discharged by {winName}"
        return some winName
      | none =>
        failures := failures ++ [name]
        continue
    let attempt : TacticM Unit := do
      if cap > 0 then
        let heartbeats ← IO.getNumHeartbeats
        withTheReader Core.Context (fun ctx =>
          { ctx with initHeartbeats := heartbeats,
                     maxHeartbeats := cap * 1000 }) do
          evalTactic rung
          unless (← getUnsolvedGoals).isEmpty do
            throwError "rung left goals open"
      else
        let heartbeats ← IO.getNumHeartbeats
        withTheReader Core.Context (fun ctx =>
          { ctx with initHeartbeats := heartbeats, maxHeartbeats := 0 }) do
          evalTactic rung
          unless (← getUnsolvedGoals).isEmpty do
            throwError "rung left goals open"
    let saved ← Tactic.saveState
    let outcome ← tryCatchRuntimeEx (tryTactic? attempt)
      (fun _ => do saved.restore; pure none)
    match outcome with
    | some _ =>
      trace[vrml.ladder] "discharged by {name}"
      return some name
    | none => failures := failures ++ [name]
  throwError "vrml: no ladder rung closed the goal (tried {failures})"

open Lean Elab Tactic in
/-- The discharger ladder. Rungs are tried in order; the first one that
closes the goal wins and its name is reported via `trace.vrml.ladder`. -/
elab "vrml_ladder" : tactic => do
  let _ ← runVrmlLadder none

/-- Copy-and-unfold visible recursive spec-fn hypotheses one step without
destroying the original folded hypotheses (so e.g. `total = f (subrange 0 idx)`
stays intact while a copy of `f (subrange 0 (idx + 1)) ≤ MAX` unfolds once via
its defining equation). Kernel-checked `have` + `rw`; zero new axioms. -/
syntax "vrml_unfold_rec_hyps" "[" ident,* "]" : tactic
open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| vrml_unfold_rec_hyps [$ids,*]) => do
    let mut copyIdx : Nat := 0
    let mut unfoldedAny : Bool := false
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
        let didRw ← tryTactic? (evalTactic (← `(tactic| rw [$idStx:ident] at $hIdent:ident)))
        if didRw.isSome then
          unfoldedAny := true
          evalTactic (← `(tactic| try norm_num at $hIdent:ident))
    if !unfoldedAny then
      throwError "vrml: no ladder rung closed the goal (vrml_unfold_rec_hyps made no progress)"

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
    (maxCtxNodes : Nat := 90000)
    (skipLargeInUnivHyps : Std.HashSet Name := {})
    (targetOnly : Bool := false) : TacticM Unit := do
  if defNames.isEmpty then return
  let defSet : Std.HashSet Name := defNames.foldl (init := {}) fun s n => s.insert n
  for _round in List.range maxRounds do
    if (← getUnsolvedGoals).isEmpty then return
    let g ← getMainGoal
    let (activeDefs, simplifyTarget, fvarIdsToSimp) ← g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let mut active : Std.HashSet Name := {}
      let mut tgtDefs : Std.HashSet Name := {}
      let mut tgtHasDef := false
      for c in tgt.getUsedConstants do
        if defSet.contains c then
          active := active.insert c
          tgtDefs := tgtDefs.insert c
          tgtHasDef := true
      if targetOnly then
        if active.isEmpty then
          return (#[], false, #[])
        let activeArr := defNames.filter (active.contains ·)
        return (activeArr, tgtHasDef, #[])
      let mut hypInfo : Array (FVarId × Array Name × Bool × Array Name) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        let isUniv := ty.isForall && !ty.isArrow
        let mut matching : Array Name := #[]
        let mut forbidden : Array Name := #[]
        for c in ty.getUsedConstants do
          if defSet.contains c then
            if isUniv && skipLargeInUnivHyps.contains c && !tgtDefs.contains c then
              forbidden := forbidden.push c
              continue
            matching := matching.push c
            if !goalOnly then
              active := active.insert c
        if !matching.isEmpty then
          hypInfo := hypInfo.push (decl.fvarId, matching, isUniv, forbidden)
      if active.isEmpty then
        return (#[], false, #[])
      let mut toSimp : Array FVarId := #[]
      for (fid, matching, _, forbidden) in hypInfo do
        if matching.any (active.contains ·) && !forbidden.any (active.contains ·) then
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
  if (← goalCtxSizeCapped g0 95000) ≥ 95000 then return false
  let isCfConst (n : Name) : Bool :=
    match n with
    | .str _ s =>
      s == "is_Break" || s == "is_Continue" || s == "is_tuple_2" ||
      s == "get_Break__0" || s == "get_Continue__0" || s == "get_tuple_2__0" ||
      s == "get_tuple_2__1" || s == "ControlFlow" || s == "tuple_2"
    | _ => false
  let isOptIte (e : Expr) : Bool :=
    e.containsConst (fun n => n == ``ite || n == ``dite) &&
    e.containsConst (fun n => match n with
      | .str _ s => s == "is_Some" || s == "is_None" || s == "get_Some__0"
      | _ => false)
  let relevant ← g0.withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    if tgt.containsConst isCfConst || isOptIte tgt then return true
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if ty.containsConst isCfConst || isOptIte ty then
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
            let mut st : SimpTheorems ← addAccessorLemmas {} accNames
            -- Also reduce `vermilion.tuple_0.is_tuple_0 u = True` for arbitrary `u`
            -- (unit-returning `Result<(), E>` calls via `?` have `is_Ok tmp ∧ is_tuple_0 (get_Ok__0 tmp)`).
            let env ← getEnv
            let t0Name := Name.mkStr2 "vermilion" "tuple_0"
            let isT0Name := Name.mkStr3 "vermilion" "tuple_0" "is_tuple_0"
            let recT0Name := Name.mkStr3 "vermilion" "tuple_0" "casesOn"
            if env.contains t0Name && env.contains isT0Name && env.contains recT0Name then
              let t0Ty := mkConst t0Name
              let isT0 := mkConst isT0Name
              let motive := mkLambda `u .default t0Ty
                (mkApp3 (mkConst ``Eq [Level.one]) (mkSort Level.zero) (mkApp isT0 (mkBVar 0)) (mkConst ``True))
              let trueRfl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkSort Level.zero) (mkConst ``True)
              let prf := mkLambda `u .default t0Ty
                (mkApp3 (mkConst recT0Name [Level.zero]) motive (mkBVar 0) trueRfl)
              if let some st' ← try some <$> st.add (.other `_vrml_is_tuple_0_eq_true) #[] prf catch _ => pure none then
                st := st'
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
  -- Recognize 1-arm or multi-arm `match ret { Ok(v1) => ..., Ok(v2) => ..., Err(_) => true }`
  -- trees: every arm is either `True`, `_ → True`, `(is_Ok ret ∧ ...) → ...`, or a nested
  -- conjunction `((is_Ok ret ∧ ...) → ...) ∧ ((¬ ...) → rest)` over the same `ret`!
  let rec extractMatchTreeArg (fuel : Nat) (e : Expr) : Option (Option FVarId) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let e := e.cleanupAnnotations
      if e.isArrow then
        let body := e.bindingBody!.cleanupAnnotations
        if body.isConstOf ``True then none
        else
          match extractIsOkArg 8 e.bindingDomain! with
          | some r => some r
          | none => extractMatchTreeArg fuel body
      else
        match e.getAppFnArgs with
        | (``And, #[lhs, rhs]) =>
          let lhs := lhs.cleanupAnnotations
          let rhs := rhs.cleanupAnnotations
          if !lhs.isArrow then none
          else
            match extractIsOkArg 8 lhs.bindingDomain! with
            | none => none
            | some r1 =>
              let rhsTriv := rhs.isConstOf ``True ||
                (rhs.isArrow && rhs.bindingBody!.cleanupAnnotations.isConstOf ``True)
              if rhsTriv then some r1
              else
                match extractMatchTreeArg fuel rhs with
                | some r2 => if r1 == r2 then some r1 else none
                | none => none
        | _ => none
  let targetArg? ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    return extractMatchTreeArg 8 tgt
  let some fvarOpt := targetArg? | return false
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
      -- Targeted `fv`-only reduction first (O(1) on arbitrary context sizes):
      -- reduces `tuple_2` accessors on `call_from_residual_*` mentioning `ret`
      -- directly to `Result.is_Err ret` without touching unrelated prior `?` hyps.
      if let some fv := fvarOpt then
        let g0 ← getMainGoal
        let (fvCtx, fvFids) ← g0.withContext do
          let mut fids : Array FVarId := #[]
          let mut accNames : Array Name := #[]
          for decl in ← getLCtx do
            unless decl.isImplementationDetail do
              let nm := decl.userName.toString
              if nm.startsWith "then_" || nm.startsWith "else_" then continue
              let ty := (← instantiateMVars decl.type).cleanupAnnotations
              if ty.containsFVar fv && ty.containsConst (fun n => match n with
                  | .str _ s => s == "is_tuple_2" || s == "get_tuple_2__0" || s == "get_tuple_2__1" ||
                                s == "is_Err" || s == "is_Ok"
                  | _ => false) then
                fids := fids.push decl.fvarId
                for c in ty.getUsedConstants do
                  match c with
                  | .str _ s =>
                    if s == "is_tuple_2" || s == "get_tuple_2__0" || s == "get_tuple_2__1" then
                      unless accNames.contains c do accNames := accNames.push c
                  | _ => pure ()
          let mut st : SimpTheorems ← addAccessorLemmas {} accNames
          for c in #[``and_true, ``true_and, ``and_false, ``false_and,
                     ``not_true_eq_false, ``not_false_eq_true, ``imp_false,
                     ``not_not, ``false_implies, ``true_implies] do
            st ← st.addConst c
          return (← Simp.mkContext { failIfUnchanged := false } #[st], fids)
        if !fvFids.isEmpty then
          match (← simpGoal g0 fvCtx (simplifyTarget := false) (fvarIdsToSimp := fvFids)).1 with
          | none => replaceMainGoal []; return true
          | some (_, g') => replaceMainGoal [g']
          let _ ← normalizeImpFalse
          evalTactic (← `(tactic| try casesm* _ ∧ _))
          if (← getUnsolvedGoals).isEmpty then return true
      -- Fallback: if `is_Err fv` isn't already exposed, unfold `iteP` & reduce `ControlFlow`
      let alreadyHasIsErr ← match fvarOpt with
        | none => pure false
        | some fv => (← getMainGoal).withContext do
          for decl in ← getLCtx do
            if decl.isImplementationDetail then continue
            let ty := (← instantiateMVars decl.type).cleanupAnnotations
            if let .const (.str _ "is_Err") _ := ty.getAppFn then
              if ty.getAppArgs.back?.map (·.cleanupAnnotations) == some (mkFVar fv) then
                return true
          return false
      if !alreadyHasIsErr then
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
      -- Unwind the `match` tree into `True` leaves (closed immediately) and
      -- `is_Ok ret` antecedent leaves (each closed via `cases fv` / `is_Ok (Err _)`).
      let mut okLeaves : List MVarId := []
      let mut work : List MVarId := [← getMainGoal]
      for _ in List.range 16 do
        let g :: rest := work | break
        work := rest
        setGoals [g]
        let tgt ← g.withContext do return (← instantiateMVars (← g.getType)).cleanupAnnotations
        if tgt.isConstOf ``True then
          evalTactic (← `(tactic| trivial))
        else if tgt.isAppOf ``And then
          evalTactic (← `(tactic| apply And.intro))
          work := (← getGoals) ++ work
        else if tgt.isArrow then
          if tgt.bindingBody!.cleanupAnnotations.isConstOf ``True then
            evalTactic (← `(tactic| (intro _; trivial)))
          else if (extractIsOkArg 8 tgt.bindingDomain!).isSome then
            let (_, g1) ← g.intro1P
            okLeaves := okLeaves ++ [g1]
          else
            let (_, g1) ← g.intro1P
            work := g1 :: work
        else
          return false
      if !work.isEmpty || okLeaves.isEmpty then return false
      for g1 in okLeaves do
        setGoals [g1]
        match fvarOpt with
        | some fv =>
          let sgs ← g1.cases fv
          for sg in sgs do
            setGoals [sg.mvarId]
            let accNames ← collectDatatypeAccessorNames sg.mvarId none
            if !accNames.isEmpty then
              let (ctx, toSimp) ← sg.mvarId.withContext do
                let okErrNames := accNames.filter fun nm =>
                  match nm with | .str _ s => s == "is_Ok" || s == "is_Err" | _ => false
                let mut st : SimpTheorems ← addAccessorLemmas {} okErrNames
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
        | none =>
          -- Direct `Result.is_Ok (Result.Err _)` antecedent
          let accNames ← collectDatatypeAccessorNames g1 none
          if !accNames.isEmpty then
            let (ctx, toSimp) ← g1.withContext do
              let okErrNames := accNames.filter fun nm =>
                match nm with | .str _ s => s == "is_Ok" || s == "is_Err" | _ => false
              let mut st : SimpTheorems ← addAccessorLemmas {} okErrNames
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
            | none => setGoals []; continue
            | some (_, g2) =>
              setGoals [g2]
              evalTactic (← `(tactic| (try casesm* _ ∧ _); contradiction))
          unless (← getUnsolvedGoals).isEmpty do return false
      setGoals []
      return true)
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
/-- Fast O(target + matching hyps) reduction of datatype/struct accessors
applied directly to constructors (`get_<S>_<f> (<S>.<Ctor> ...)` or
`is_<Ctor> (<S>.<Ctor> ...)`). Avoids unfolding any user spec definitions and
never touches unrelated hypotheses. Purely kernel-checked. -/
private def reduceStructProjections (targetOnly : Bool := false) (cap : Nat := 1500) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  let g ← getMainGoal
  let env ← getEnv
  -- Find accessor constants `get_*` / `is_*` applied directly to a constructor
  -- in `e` (e.g., `WalkCounters.get_WalkCounters_leaf_count (WalkCounters.WalkCounters ...)`).
  let scanDirectAccessors (root : Expr) (accIn : Array Name) : Array Name := Id.run do
    let mut acc := accIn
    let mut stack : Array Expr := #[root]
    let mut steps : Nat := 0
    while !stack.isEmpty && steps < 4000 do
      steps := steps + 1
      let e := stack.back!.cleanupAnnotations
      stack := stack.pop
      if let .const fnName _ := e.getAppFn then
        if let .str _ s := fnName then
          if s.startsWith "get_" || s.startsWith "is_" then
            if let some lastArg := e.getAppArgs.back? then
              if let .const argFn _ := lastArg.cleanupAnnotations.getAppFn then
                if let some (.ctorInfo _) := env.find? argFn then
                  unless acc.contains fnName do
                    acc := acc.push fnName
      match e with
      | .app f a => stack := (stack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    return acc
  let (accNames, simpTgt, toSimp) ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let mut acc := scanDirectAccessors tgt #[]
    let tgtHas := !acc.isEmpty
    let mut hyps : Array FVarId := #[]
    if !targetOnly then
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        let before := acc.size
        let acc' := scanDirectAccessors ty acc
        if acc'.size > before || (!acc.isEmpty && acc.any (fun nm => ty.containsConst (· == nm))) then
          -- Only simplify hypotheses that actually contain a direct accessor-on-ctor redex
          let localAcc := scanDirectAccessors ty #[]
          if !localAcc.isEmpty then
            acc := acc'
            hyps := hyps.push decl.fvarId
    -- Keep small non-universal hypotheses synchronized whenever an accessor
    -- `get_*` is reduced to a raw `.i` projection in the target (so `omega`
    -- unifies `counters_2.6` in target with `counters_2.6` in bounds hyps!).
    if !acc.isEmpty then
      for decl in ← getLCtx do
        if decl.isImplementationDetail || hyps.contains decl.fvarId then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if !(ty.isForall && !ty.isArrow) && exprSmallEnough ty 450 &&
           acc.any (fun nm => ty.containsConst (· == nm)) then
          hyps := hyps.push decl.fvarId
    return (acc, tgtHas, hyps)
  if accNames.isEmpty then return false
  let saved ← Tactic.saveState
  let hb ← IO.getNumHeartbeats
  let ok ← tryCatchRuntimeEx (withoutRecover do
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := hb, maxHeartbeats := cap * 1000 }) do
      let ctx ← g.withContext do
        let mut st : SimpTheorems ← addAccessorLemmas {} accNames
        for c in #[``and_true, ``true_and, ``and_false, ``false_and,
                   ``not_true_eq_false, ``not_false_eq_true, ``not_not,
                   ``if_true, ``if_false, ``ite_true, ``ite_false,
                   ``dite_true, ``dite_false] do
          st ← st.addConst c
        Simp.mkContext { failIfUnchanged := false } #[st]
      match (← simpGoal g ctx (simplifyTarget := simpTgt) (fvarIdsToSimp := toSimp)).1 with
      | none => replaceMainGoal []; return true
      | some (_, g') =>
        if g' != g then
          replaceMainGoal [g']
          return true
        return false)
    (fun _ => do saved.restore; return false)
  return ok

open Lean Meta Elab Tactic in
/-- O(hyps) 1-step equality closer: closes `a = b` from `b = a`, or via a single
shared intermediate term `c` (`a = c` / `c = a` and `c = b` / `b = c`) under
syntactic equality — zero spec unfolding. -/
private def tryEqOneStep : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let g ← getMainGoal
  let prf? ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let (``Eq, #[_, lhs, rhs]) := tgt.getAppFnArgs | return none
    let lhs := lhs.cleanupAnnotations
    let rhs := rhs.cleanupAnnotations
    if lhs == rhs then return some (← mkEqRefl lhs)
    let mut fromLhs : Array (Expr × Expr) := #[] -- (other, proof of lhs = other)
    let mut toRhs : Array (Expr × Expr) := #[]   -- (other, proof of other = rhs)
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``Eq, #[_, a, b]) =>
        let a := a.cleanupAnnotations
        let b := b.cleanupAnnotations
        let f := mkFVar decl.fvarId
        if a == lhs && b == rhs then return some f
        if a == rhs && b == lhs then return some (← mkEqSymm f)
        if a == lhs then fromLhs := fromLhs.push (b, f)
        else if b == lhs then fromLhs := fromLhs.push (a, ← mkEqSymm f)
        if b == rhs then toRhs := toRhs.push (a, f)
        else if a == rhs then toRhs := toRhs.push (b, ← mkEqSymm f)
      | _ => pure ()
    for (mid, p1) in fromLhs do
      for (mid2, p2) in toRhs do
        if mid == mid2 then
          return some (← mkEqTrans p1 p2)
    return none
  if let some prf := prf? then
    g.assign prf
    replaceMainGoal []
    return true
  return false

open Lean Meta Elab Tactic in
/-- Zero-unfold backward-chaining closer against local hypotheses. Matches the
goal's head constant against universally quantified / implicative local
hypotheses under `.reducible` transparency (never unfolds user spec defs or
`BitVec`!) and discharges side conditions via `assumption`/`rfl`/`vrml_fast_omega`/`omega`. -/
private partial def abstractCloseGoal (depth : Nat := 2) (didPrep : Bool := false) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let tryCheap : TacticM Bool := do
    let savedC ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (withoutRecover do
      let ok1 ← withTransparency .reducible do
        tryTactic? (evalTactic (← `(tactic| first | assumption | rfl | trivial)))
      if ok1.isSome && (← getUnsolvedGoals).isEmpty then return true
      if ← tryEqOneStep then return true
      let ok2 ← tryTactic? (evalTactic (← `(tactic| first | vrml_fast_omega | omega)))
      return ok2.isSome && (← getUnsolvedGoals).isEmpty)
      (fun _ => do savedC.restore; pure false)
    if !ok then savedC.restore
    return ok
  if ← tryCheap then return true
  if !didPrep then
    let _ ← reduceStructProjections (targetOnly := true) (cap := 1000)
    if (← getUnsolvedGoals).isEmpty then return true
    evalTactic (← `(tactic| ((try intros); (try casesm* _ ∧ _))))
    if (← getUnsolvedGoals).isEmpty then return true
    let cImp ← normalizeImpFalse
    if (← getUnsolvedGoals).isEmpty then return true
    if cImp then
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if (← getUnsolvedGoals).isEmpty then return true
    let cMp ← fireExactHypMP
    if (← getUnsolvedGoals).isEmpty then return true
    let cCh ← fireChooseSpecMP
    if (← getUnsolvedGoals).isEmpty then return true
    if cMp || cCh then
      let _ ← normalizeImpFalse
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if (← getUnsolvedGoals).isEmpty then return true
      let _ ← fireExactHypMP
      let _ ← fireChooseSpecMP
      evalTactic (← `(tactic| try casesm* _ ∧ _))
      if (← getUnsolvedGoals).isEmpty then return true
    collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
    if (← getUnsolvedGoals).isEmpty then return true
    let _ ← substLoopExitEq
    if (← getUnsolvedGoals).isEmpty then return true
    if ← tryCheap then return true
  else
    evalTactic (← `(tactic| ((try intros); (try casesm* _ ∧ _))))
    if (← getUnsolvedGoals).isEmpty then return true
    let _ ← substLoopExitEq
    if (← getUnsolvedGoals).isEmpty then return true
    if ← tryCheap then return true
  let tgt ← (← getMainGoal).withContext do
    pure (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  -- Fast Seq-empty closer: `s = Vermilion.Seq.empty` via `s.len = 0`
  match tgt.getAppFnArgs with
  | (``Eq, #[_, lhs, rhs]) =>
    if rhs.cleanupAnnotations.isAppOf ``Vermilion.Seq.empty ||
       lhs.cleanupAnnotations.isAppOf ``Vermilion.Seq.empty then
      let savedSeq ← Tactic.saveState
      let seqOk ← tryCatchRuntimeEx (withoutRecover do
        if lhs.cleanupAnnotations.isAppOf ``Vermilion.Seq.empty then
          evalTactic (← `(tactic| apply Eq.symm))
        evalTactic (← `(tactic| apply vrml_seq_eq_empty_of_len_zero))
        if ← tryCheap then return true
        return false)
        (fun _ => pure false)
      if seqOk && (← getUnsolvedGoals).isEmpty then return true
      savedSeq.restore
  | _ => pure ()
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
          if !(← abstractCloseGoal (depth - 1) (didPrep := true)) then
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
      if !(← abstractCloseGoal depth (didPrep := true)) then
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
      if !(← abstractCloseGoal depth (didPrep := true)) then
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
/-- Rewrite local struct-field equations `h : get_<S>_<f> x = rhs` (such as
`Elf64HeaderInfo.get_e_phnum hdr = spec_u16_le elf 56`) across other small
non-quantified hypotheses so arithmetic/implicational hypotheses over `hdr`
unify directly with unfolded `spec_elf64_exec_header_valid` / layout specs in
Stage 2 without unfolding `spec_u16_le`/`spec_u64_le` or hitting Stage 3. -/
private def rewriteLocalFieldEqs (cap : Nat := 1200) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  let g ← getMainGoal
  let (eqFids, lhsHeads) ← g.withContext do
    let mut fids : Array FVarId := #[]
    let mut heads : Array Name := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``Eq, #[_, lhs, rhs]) =>
        let lhs := lhs.cleanupAnnotations
        let rhs := rhs.cleanupAnnotations
        if lhs == rhs then continue
        if let .const (.str _ s) _ := lhs.getAppFn then
          if s.startsWith "get_" && !rhs.containsConst (fun n => n == lhs.getAppFn.constName!) then
            if fids.size < 16 then
              fids := fids.push decl.fvarId
              unless heads.contains lhs.getAppFn.constName! do
                heads := heads.push lhs.getAppFn.constName!
      | _ => pure ()
    return (fids, heads)
  if eqFids.isEmpty then return false
  let saved ← Tactic.saveState
  let hb ← IO.getNumHeartbeats
  let ok ← tryCatchRuntimeEx (withoutRecover do
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := hb, maxHeartbeats := cap * 1000 }) do
      let (ctx, toSimp) ← g.withContext do
        let mut st : SimpTheorems := {}
        for fid in eqFids do
          st ← st.add (.fvar fid) #[] (mkFVar fid)
        let mut targets : Array FVarId := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail || eqFids.contains decl.fvarId then continue
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          if ty.isForall && !ty.isArrow then continue
          if lhsHeads.any (fun nm => ty.containsConst (· == nm)) then
            targets := targets.push decl.fvarId
        return (← Simp.mkContext { failIfUnchanged := false } #[st], targets)
      if toSimp.isEmpty then return false
      match (← simpGoal g ctx (simplifyTarget := false) (fvarIdsToSimp := toSimp)).1 with
      | none => replaceMainGoal []; return true
      | some (_, g') =>
        if g' != g then
          replaceMainGoal [g']
          return true
        return false)
    (fun _ => do saved.restore; return false)
  return ok

open Lean Meta Elab Tactic in
/-- Targeted O(matching hyps) short-circuit boolean propagation: substitutes
known bare `Prop` FVars (`tmp_ : Prop` with `h : tmp_` or `h : ¬ tmp_`) ONLY
into hypotheses/target that actually mention them, then runs `normalizeImpFalse`
and `fireExactHypMP` so Rust short-circuit `a || b` / `a && b` chains collapse
to flat `¬ a`, `¬ b` (or `a`, `b`) facts in Stages 0–2 without full-context `simp`. -/
private def propagateBarePropHypsTargeted (cap : Nat := 1500) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  let saved ← Tactic.saveState
  let hb ← IO.getNumHeartbeats
  let ok ← tryCatchRuntimeEx (withoutRecover do
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := hb, maxHeartbeats := cap * 1000 }) do
      let mut anyChanged := false
      for _ in List.range 2 do
        if (← getUnsolvedGoals).isEmpty then return true
        let g ← getMainGoal
        let (eqFids, bareFVs, toSimp, simpTgt) ← g.withContext do
          let isBarePropFVar (e : Expr) : MetaM (Option FVarId) := do
            match e.cleanupAnnotations with
            | .fvar fid =>
              let d ← fid.getDecl
              if (← instantiateMVars d.type).cleanupAnnotations.isProp then
                return some fid
              else return none
            | _ => return none
          let mut fids : Array FVarId := #[]
          let mut bvs : Array FVarId := #[]
          for decl in ← getLCtx do
            if decl.isImplementationDetail then continue
            let ty := (← instantiateMVars decl.type).cleanupAnnotations
            if let some bv ← isBarePropFVar ty then
              fids := fids.push decl.fvarId
              unless bvs.contains bv do bvs := bvs.push bv
            else
              match ty.getAppFnArgs with
              | (``Not, #[inner]) =>
                if let some bv ← isBarePropFVar inner then
                  fids := fids.push decl.fvarId
                  unless bvs.contains bv do bvs := bvs.push bv
              | _ => pure ()
          if bvs.isEmpty then return (#[], #[], #[], false)
          let mut targets : Array FVarId := #[]
          for decl in ← getLCtx do
            if decl.isImplementationDetail || fids.contains decl.fvarId then continue
            let ty := (← instantiateMVars decl.type).cleanupAnnotations
            if ty.isForall && !ty.isArrow then continue
            if bvs.any (fun bv => ty.containsFVar bv) then
              targets := targets.push decl.fvarId
          let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
          let stgt := bvs.any (fun bv => tgt.containsFVar bv)
          return (fids, bvs, targets, stgt)
        if bareFVs.isEmpty || (!simpTgt && toSimp.isEmpty) then break
        let ctx ← g.withContext do
          let mut st : SimpTheorems := {}
          for fid in eqFids do
            st ← st.add (.fvar fid) #[] (mkFVar fid)
          for c in #[``true_iff, ``iff_true, ``false_iff, ``iff_false,
                     ``true_implies, ``false_implies, ``not_true_eq_false,
                     ``not_false_eq_true, ``and_true, ``true_and,
                     ``and_false, ``false_and, ``iff_self, ``not_not] do
            st ← st.addConst c
          Simp.mkContext { failIfUnchanged := false } #[st]
        match (← simpGoal g ctx (simplifyTarget := simpTgt) (fvarIdsToSimp := toSimp)).1 with
        | none => replaceMainGoal []; return true
        | some (_, g') =>
          if g' == g then break
          replaceMainGoal [g']
          anyChanged := true
        let _ ← normalizeImpFalse
        evalTactic (← `(tactic| try casesm* _ ∧ _))
        if (← getUnsolvedGoals).isEmpty then return true
        let _ ← fireExactHypMP
        let _ ← normalizeImpFalse
        evalTactic (← `(tactic| try casesm* _ ∧ _))
        if (← getUnsolvedGoals).isEmpty then return true
      return anyChanged)
    (fun _ => do saved.restore; return false)
  return ok

open Lean Meta Elab Tactic in
/-- Rewrite TARGET ONLY using local non-quantified equalities `h : lhs = rhs`
(or `Eq.symm h` when `rhs` is a non-variable spec application occurring in the
target and `lhs` does not re-introduce `rhs`'s head constant). Enables Stage 2
1-step goal unfolding to compose directly with already-proved spec equalities
(e.g. `spec_elf_table_page_file_off ... = Some foff`, `spec_elf_pte_at ... = Some e`,
`get_Some__0 tmp = spec_u64_le_bits ...`) without unfolding inner specs. -/
private def rewriteTargetWithLocalEqs (cap : Nat := 2000) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  let g ← getMainGoal
  let rwProofs ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let tgtConsts : Std.HashSet Name :=
      tgt.getUsedConstants.foldl (init := {}) fun s n => s.insert n
    let isAccessorHead (nm : Name) : Bool :=
      match nm with
      | .str _ s => s.startsWith "get_" || s.startsWith "is_"
      | _ => false
    let isGoodHead (e : Expr) : Option Name :=
      if !e.isApp then none
      else match e.getAppFn with
        | .const nm _ =>
          if nm == ``Eq || nm == ``And || nm == ``Or || nm == ``Not || nm == ``Iff ||
             nm == ``HAdd.hAdd || nm == ``HSub.hSub || nm == ``HMul.hMul ||
             nm == ``HDiv.hDiv || nm == ``HMod.hMod || nm == ``OfNat.ofNat ||
             nm == ``ite || nm == ``dite || nm == ``Vermilion.iteP then none
          else if tgtConsts.contains nm then some nm
          else none
        | _ => none
    let mut prfs : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if prfs.size ≥ 48 then break
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``Eq, #[_, lhs, rhs]) =>
        let lhs := lhs.cleanupAnnotations
        let rhs := rhs.cleanupAnnotations
        if lhs == rhs then continue
        -- Priority 1: `accessor/var = spec_app` where `spec_app` occurs in target -> rewrite `spec_app` to `accessor/var`
        let rhsGood := isGoodHead rhs
        let lhsGood := isGoodHead lhs
        let preferSymm :=
          match rhsGood with
          | some rNm =>
            !isAccessorHead rNm && !lhs.containsConst (· == rNm) &&
            (lhs.isFVar || (match lhsGood with | some lNm => isAccessorHead lNm | none => false)) &&
            (tgt.find? (fun e => e.cleanupAnnotations == rhs)).isSome
          | none => false
        if preferSymm then
          if let some symm ← try some <$> mkEqSymm (mkFVar decl.fvarId) catch _ => pure none then
            prfs := prfs.push symm
            continue
        if let some hNm := lhsGood then
          let rhsIsNonAccApp := match rhs.getAppFn with
            | .const rNm _ => rhs.isApp && !isAccessorHead rNm && rNm != ``OfNat.ofNat &&
                !(match rNm with | .str _ s => s.startsWith "ExecInterval" || s.startsWith "Some" || s.startsWith "Ok" | _ => false)
            | _ => false
          if !rhs.containsConst (· == hNm) &&
             !(isAccessorHead hNm && rhsIsNonAccApp && !tgtConsts.contains hNm) &&
             (tgt.find? (fun e => e.cleanupAnnotations == lhs)).isSome then
            -- Never rewrite `get_Some__0 tmp__` to a sibling spec `spec_u64_le` when target doesn't want it
            let skipSiblingSpec := isAccessorHead hNm &&
              (match rhs.getAppFn with | .const (.str _ rs) _ => rs.startsWith "spec_" | _ => false)
            if !skipSiblingSpec then
              prfs := prfs.push (mkFVar decl.fvarId)
              continue
        if let some hNm := rhsGood then
          if !lhs.containsConst (· == hNm) &&
             (tgt.find? (fun e => e.cleanupAnnotations == rhs)).isSome then
            if let some symm ← try some <$> mkEqSymm (mkFVar decl.fvarId) catch _ => pure none then
              prfs := prfs.push symm
      | _ => pure ()
    return prfs
  if rwProofs.isEmpty then return false
  let saved ← Tactic.saveState
  let hb ← IO.getNumHeartbeats
  let ok ← tryCatchRuntimeEx (withoutRecover do
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := hb, maxHeartbeats := cap * 1000 }) do
      let ctx ← g.withContext do
        let mut st : SimpTheorems := {}
        for (p, idx) in rwProofs.zipIdx do
          st ← st.add (.other (Name.mkSimple s!"_vrml_tgt_eq_{idx}")) #[] p
        Simp.mkContext { failIfUnchanged := false } #[st]
      match (← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := #[])).1 with
      | none => replaceMainGoal []; return true
      | some (_, g') =>
        if g' != g then
          replaceMainGoal [g']
          return true
        return false)
    (fun _ => do saved.restore; return false)
  return ok

open Lean Meta Elab Tactic in
/-- Zero-unfold branch-join closer: detects paired `P → x = e1` and `(¬ P) → x = e2`
(including `a ≠ b` / `a = b` pairs after `not_not` simplification!) where free
variable `x` occurs in the goal (e.g. loop-body state join `counters_2 = tmp__post_2` /
`counters_2 = counters` and `leaves_3 = tmp__post` / `leaves_3 = leaves_2` in
`walk_pml4_root`/`walk_pdpt_level`/`walk_pd_level`/`walk_pt_level`), splits `P`
once, fires MP + `reduceTryControlFlow` + MP, substitutes `x`, reduces struct
projections, and closes each branch via `abstractCloseGoal` / `vrml_fast_omega`
without unfolding monolithic specs. -/
private partial def tryBranchJoinClose (cap : Nat := 3000) (depth : Nat := 3) (isTop : Bool := true) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  if depth == 0 then return false
  let splitConds ← (← getMainGoal).withContext do
    let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    let tgtFVars := (collectFVars {} tgt).fvarIds
    -- Map each branch antecedent to `(canonicalAtom, isNegated, rawAntecedent)`
    -- so both `(P, ¬ P)` and `(a = b, a ≠ b)` pair up cleanly.
    let mut posConds : Array (Expr × Expr × FVarId) := #[]
    let mut negConds : Array (Expr × Expr × FVarId) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if !ty.isArrow then continue
      let dom := ty.bindingDomain!.cleanupAnnotations
      let body := ty.bindingBody!.cleanupAnnotations
      let lhs? : Option Expr :=
        match body.getAppFnArgs with
        | (``Eq, #[_, lhs, _]) => some lhs.cleanupAnnotations
        | (``Iff, #[lhs, _]) => some lhs.cleanupAnnotations
        | _ => none
      if let some lhs := lhs? then
        if let .fvar xfv := lhs then
          if tgtFVars.contains xfv then
            match dom.getAppFnArgs with
            | (``Not, #[inner]) =>
              negConds := negConds.push (inner.cleanupAnnotations, dom, xfv)
            | (``Ne, #[t, a, b]) =>
              posConds := posConds.push (dom, dom, xfv)
              let eqE := mkApp3 (mkConst ``Eq [Level.one]) t a.cleanupAnnotations b.cleanupAnnotations
              negConds := negConds.push (eqE, dom, xfv)
            | (``Eq, #[t, a, b]) =>
              let eqE := mkApp3 (mkConst ``Eq [Level.one]) t a.cleanupAnnotations b.cleanupAnnotations
              posConds := posConds.push (eqE, dom, xfv)
            | _ =>
              posConds := posConds.push (dom, dom, xfv)
    let mut out : Array Expr := #[]
    for (atom, rawPos, xfv) in posConds do
      if negConds.any (fun (qAtom, _, yfv) => yfv == xfv && qAtom == atom) then
        unless out.any (· == rawPos) do
          out := out.push rawPos
    return out
  if splitConds.isEmpty then return false
  let saved ← Tactic.saveState
  let runBody : TacticM Bool := do
    for cond in splitConds[:min splitConds.size 2] do
      let savedC ← Tactic.saveState
      let branchOk ← tryCatchRuntimeEx (withoutRecover do
        let (gPos, gNeg) ← byCasesExpr `_vrml_bjoin cond
        for bg in #[gPos, gNeg] do
          setGoals [bg]
          -- If `¬ (a = b)` was introduced by `byCasesExpr`, also assert `a ≠ b`
          -- (`Ne a b`) so syntactic `fireExactHypMP` matches `a ≠ b → ...`!
          let neAdd? ← bg.withContext do
            for decl in ← getLCtx do
              if decl.userName.eraseMacroScopes == `_vrml_bjoin then
                let ty := (← instantiateMVars decl.type).cleanupAnnotations
                match ty.getAppFnArgs with
                | (``Not, #[inner]) =>
                  match inner.cleanupAnnotations.getAppFnArgs with
                  | (``Eq, #[_, a, b]) =>
                    let neTy ← mkAppM ``Ne #[a, b]
                    return some (neTy, mkFVar decl.fvarId)
                  | _ => pure ()
                | _ => pure ()
            return none
          if let some (neTy, nePrf) := neAdd? then
            let curG ← getMainGoal
            let g' ← curG.assert `_vrml_bjoin_ne neTy nePrf
            let (_, g'') ← g'.intro1P
            replaceMainGoal [g'']
          -- Targeted branch-join MP: fire ONLY hypotheses matching `_vrml_bjoin` /
          -- `_vrml_bjoin_ne` whose body is an `Eq` (or nested `→ ... → Eq`), a
          -- `ControlFlow`/`Result` early-return fact, or a small non-quantified fact
          -- (skipping giant `∀ va, spec_pt_walk_va ...` hyps that blow the budget!).
          let rec isNestedEq (fuel : Nat) (e : Expr) : Bool :=
            match fuel with
            | 0 => false
            | fuel + 1 =>
              let e := e.cleanupAnnotations
              if e.isAppOf ``Eq || e.isAppOf ``Iff then true
              else if e.isArrow then isNestedEq fuel e.bindingBody!
              else false
          let isCfOrRes (e : Expr) : Bool :=
            e.containsConst fun n =>
              match n with
              | .str _ s => s == "ControlFlow" || s == "is_Break" || s == "is_Continue" ||
                            s == "tuple_2" || s == "is_Ok" || s == "is_Err"
              | _ => false
          let mut firedCf := false
          let mut bjIdx : Nat := 0
          for _ in List.range 2 do
            if (← getUnsolvedGoals).isEmpty then break
            let toFire ← (← getMainGoal).withContext do
              let mut knownPos : Array (Expr × FVarId) := #[]
              let mut existing : Array Expr := #[]
              for decl in ← getLCtx do
                if decl.isImplementationDetail then continue
                let ty := (← instantiateMVars decl.type).cleanupAnnotations
                existing := existing.push ty
                let nm := decl.userName.eraseMacroScopes
                if nm == `_vrml_bjoin || nm == `_vrml_bjoin_ne ||
                   nm.toString.startsWith "_vrml_bjmp_" || !ty.isArrow then
                  knownPos := knownPos.push (ty, decl.fvarId)
              let mut out : Array (Expr × Expr × Bool) := #[]
              for decl in ← getLCtx do
                if decl.isImplementationDetail then continue
                let ty := (← instantiateMVars decl.type).cleanupAnnotations
                if !ty.isArrow then continue
                let dom := ty.bindingDomain!.cleanupAnnotations
                let body := ty.bindingBody!.cleanupAnnotations
                if body.isConstOf ``False then continue
                if let some (_, dFid) := knownPos.find? (·.1 == dom) then
                  let bNorm := body.headBeta.cleanupAnnotations
                  if existing.any (· == bNorm) || out.any (·.1 == bNorm) then continue
                  let isUniv := bNorm.isForall && !bNorm.isArrow
                  let cf := isCfOrRes bNorm
                  let keep := isNestedEq 4 bNorm || cf || (!isUniv && exprSmallEnough bNorm 350)
                  if keep then
                    out := out.push (bNorm, mkApp (mkFVar decl.fvarId) (mkFVar dFid), cf)
              return out
            if toFire.isEmpty then break
            for (prop, prf, cf) in toFire do
              if cf then firedCf := true
              let curG ← getMainGoal
              let g' ← curG.assert (Name.mkSimple s!"_vrml_bjmp_{bjIdx}") prop prf
              let (_, g'') ← g'.intro1P
              replaceMainGoal [g'']
              bjIdx := bjIdx + 1
            let _ ← normalizeImpFalse
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            if firedCf then
              let _ ← reduceTryControlFlow (cap := min cap 1200)
              if (← getUnsolvedGoals).isEmpty then break
              let _ ← normalizeImpFalse
              evalTactic (← `(tactic| try casesm* _ ∧ _))
          if (← getUnsolvedGoals).isEmpty then continue
          -- Rewrite TARGET ONLY with `x = rhs` equalities (never blowing up 80
          -- hypotheses with a 30k-node `WalkCounters` RHS!) and immediately reduce
          -- struct projections + `Seq.len_update` on the target after each rewrite!
          for _ in List.range 5 do
            if (← getUnsolvedGoals).isEmpty then break
            let curG ← getMainGoal
            let eqFids ← curG.withContext do
              let curTgt := (← instantiateMVars (← curG.getType)).cleanupAnnotations
              let curFVs := (collectFVars {} curTgt).fvarIds
              let mut out : Array FVarId := #[]
              for decl in ← getLCtx do
                if decl.isImplementationDetail then continue
                let ty := (← instantiateMVars decl.type).cleanupAnnotations
                match ty.getAppFnArgs with
                | (``Eq, #[_, lhs, rhs]) =>
                  let lhs := lhs.cleanupAnnotations
                  let rhs := rhs.cleanupAnnotations
                  if let .fvar fv := lhs then
                    if curFVs.contains fv && !rhs.containsFVar fv then
                      out := out.push decl.fvarId
                | (``Iff, #[lhs, rhs]) =>
                  let lhs := lhs.cleanupAnnotations
                  let rhs := rhs.cleanupAnnotations
                  if let .fvar fv := lhs then
                    if curFVs.contains fv && !rhs.containsFVar fv then
                      out := out.push decl.fvarId
                | _ => pure ()
              return out
            if eqFids.isEmpty then break
            let eqCtx ← curG.withContext do
              let mut st : SimpTheorems := {}
              for efid in eqFids do
                st ← st.add (.fvar efid) #[] (mkFVar efid)
              for c in #[``true_implies, ``false_implies, ``true_iff, ``iff_true,
                         ``false_iff, ``iff_false] do
                st ← st.addConst c
              Simp.mkContext { failIfUnchanged := false } #[st]
            match (← simpGoal curG eqCtx (simplifyTarget := true) (fvarIdsToSimp := #[])).1 with
            | none => replaceMainGoal []; break
            | some (_, gRw) =>
              if gRw == curG then break
              replaceMainGoal [gRw]
            let _ ← reduceStructProjections (targetOnly := true) (cap := 1500)
            if (← getUnsolvedGoals).isEmpty then break
            let hasSeqUpd ← (← getMainGoal).withContext do
              return (← instantiateMVars (← getMainTarget)).containsConst (· == ``Vermilion.Seq.update)
            if hasSeqUpd then
              evalTactic (← `(tactic| try simp only [Vermilion.Seq.len_update, Vermilion.Seq.len_push]))
              if (← getUnsolvedGoals).isEmpty then break
          if (← getUnsolvedGoals).isEmpty then continue
          if ← tryExactHyp then continue
          if ← abstractCloseGoal (depth := 2) (didPrep := false) then continue
          if ← tryFastOmega then continue
          -- Only collapse in-range `%` / `emod` on TARGET when target actually mentions `%`/`emod`!
          let tgtHasMod ← (← getMainGoal).withContext do
            return (← instantiateMVars (← getMainTarget)).containsConst fun n =>
              n == ``HMod.hMod || n == ``Vermilion.emod
          if tgtHasMod then
            collapseInRangeEmods (allowOmega := true) (doReduceMod := false) (targetOnly := true)
            if (← getUnsolvedGoals).isEmpty then continue
            if ← tryExactHyp then continue
            if ← abstractCloseGoal (depth := 2) (didPrep := false) then continue
            if ← tryFastOmega then continue
          let conjOk ← tryTactic? (evalTactic (← `(tactic|
            (repeat' apply And.intro; all_goals first | vrml_rfl | vrml_fast_omega | assumption))))
          if conjOk.isSome && (← getUnsolvedGoals).isEmpty then continue
          if depth > 1 then
            if ← tryBranchJoinClose (cap := cap) (depth := depth - 1) (isTop := false) then
              if (← getUnsolvedGoals).isEmpty then continue
          return false
        setGoals []
        return true)
        (fun _ => pure false)
      if branchOk && (← getUnsolvedGoals).isEmpty then
        return true
      savedC.restore
    return false
  let ok ← tryCatchRuntimeEx (withoutRecover do
    if isTop then
      let hb ← IO.getNumHeartbeats
      withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := hb, maxHeartbeats := cap * 1000 }) runBody
    else
      runBody)
    (fun _ => pure false)
  if !ok then saved.restore
  return ok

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
  -- Fast O(hyps) pre-check BEFORE expensive `collapseInRangeEmods (allowOmega := true)`:
  -- only proceed if some hypothesis actually contains `< _ + 1` (even under `emod`).
  let hasPlusOneLt ← (← getMainGoal).withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      match ty.getAppFnArgs with
      | (``LT.lt, #[t, _, lhs, rhs]) =>
        if t.cleanupAnnotations.isConstOf ``Int && lhs.cleanupAnnotations.isFVar then
          let r := rhs.cleanupAnnotations
          if r.containsConst (· == ``HAdd.hAdd) then
            return true
      | _ => pure ()
    return false
  if !hasPlusOneLt then
    throwError "vrml_abstract_loop_step: no `< _ + 1` induction bound"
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
  -- Fallback 2: split a linear `Int` inequality antecedent `cond` of a `then_*`/`else_*`
  -- conditional hypothesis (e.g. `va ≥ page_va`), fire MP + instantiate matching
  -- target-equality universal hyps (`∀ va, ... → spec_walk ... va = Mapped ...`),
  -- rewrite target + reduce struct projections, and close both branches!
  let condCands ← (← getMainGoal).withContext do
    let mut out : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let nm := decl.userName.toString
      if !nm.startsWith "then_" && !nm.startsWith "else_" then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if !ty.isArrow then continue
      let dom := ty.bindingDomain!.cleanupAnnotations
      let isLinIneq := match dom.getAppFnArgs with
        | (``GE.ge, #[t, _, _, _]) | (``LE.le, #[t, _, _, _])
        | (``LT.lt, #[t, _, _, _]) | (``GT.gt, #[t, _, _, _]) =>
          t.cleanupAnnotations.isConstOf ``Int
        | _ => false
      if isLinIneq && exprSmallEnough dom 120 then
        unless out.any (· == dom) do out := out.push dom
    return out
  let tryCloseCondBranch : TacticM Bool := do
    let _ ← fireExactHypMP
    let _ ← normalizeImpFalse
    evalTactic (← `(tactic| try casesm* _ ∧ _))
    collapseInRangeEmods (allowOmega := true) (doReduceMod := false)
    let _ ← fireExactHypMP
    let _ ← normalizeImpFalse
    evalTactic (← `(tactic| try casesm* _ ∧ _))
    if ← abstractCloseGoal (depth := 2) then return true
    -- Instantiate `∀ x : Int, P₁ → ... → lhs = rhs` hyps where `lhs` occurs in target
    let g0 ← getMainGoal
    let instHyps ← g0.withContext do
      let tgt := (← instantiateMVars (← g0.getType)).cleanupAnnotations
      let tgtConsts : Std.HashSet Name :=
        tgt.getUsedConstants.foldl (init := {}) fun s n => s.insert n
      let mut intFVs : Array Expr := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if (← instantiateMVars d.type).cleanupAnnotations.isConstOf ``Int then
          intFVs := intFVs.push (mkFVar d.fvarId)
      let mut out : Array (FVarId × Expr) := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty := (← instantiateMVars d.type).cleanupAnnotations
        if ty.isForall && !ty.isArrow && ty.bindingDomain!.cleanupAnnotations.isConstOf ``Int then
          let mut b := ty.bindingBody!
          while b.isArrow do b := b.bindingBody!
          match b.cleanupAnnotations.getAppFnArgs with
          | (``Eq, #[_, lhs, _]) =>
            if let .const hNm _ := lhs.cleanupAnnotations.getAppFn then
              if tgtConsts.contains hNm then
                for iv in intFVs do
                  let appArg := (ty.bindingBody!.instantiate1 iv).cleanupAnnotations
                  let mut b2 := appArg
                  while b2.isArrow do b2 := b2.bindingBody!
                  match b2.cleanupAnnotations.getAppFnArgs with
                  | (``Eq, #[_, lhs2, _]) =>
                    let lhs2c := lhs2.cleanupAnnotations
                    if (tgt.find? (fun e => e.cleanupAnnotations == lhs2c)).isSome then
                      out := out.push (d.fvarId, iv)
                  | _ => pure ()
          | _ => pure ()
      return out
    let mut iIdx : Nat := 0
    for (hFid, iv) in instHyps[:min instHyps.size 4] do
      let curG ← getMainGoal
      let appPrf? ← curG.withContext do
        try
          let mut prf := mkApp (mkFVar hFid) iv
          let mut curTy ← inferType prf
          let mut ok := true
          for _ in List.range 4 do
            curTy := curTy.cleanupAnnotations
            if !curTy.isArrow then break
            let dom := curTy.bindingDomain!.cleanupAnnotations
            let m ← mkFreshExprMVar dom
            let savedM ← Tactic.saveState
            let origG ← getGoals
            setGoals [m.mvarId!]
            let mOk ← tryCatchRuntimeEx (withoutRecover do
              evalTactic (← `(tactic| repeat' apply And.intro; all_goals first | assumption | vrml_fast_omega | omega))
              pure (← getUnsolvedGoals).isEmpty) (fun _ => pure false)
            if mOk then
              let dPrf ← instantiateMVars m
              setGoals origG
              prf := mkApp prf dPrf
              curTy ← inferType prf
            else
              savedM.restore
              ok := false
              break
          if ok then return some (curTy, prf) else return none
        catch _ => return none
      if let some (eqTy, eqPrf) := appPrf? then
        let g' ← curG.assert (Name.mkSimple s!"_vrml_inst_eq_{iIdx}") eqTy eqPrf
        let (_, g'') ← g'.intro1
        replaceMainGoal [g'']
        iIdx := iIdx + 1
    let _ ← rewriteTargetWithLocalEqs (cap := 1500)
    let _ ← reduceStructProjections (targetOnly := true) (cap := 1000)
    if (← getUnsolvedGoals).isEmpty then return true
    if ← abstractCloseGoal (depth := 2) then return true
    let ok2 ← tryTactic? (evalTactic (← `(tactic|
      (repeat' apply And.intro; all_goals (try intros); all_goals first | vrml_rfl | assumption | vrml_fast_omega | omega | grind))))
    return ok2.isSome && (← getUnsolvedGoals).isEmpty
  for cond in condCands[:min condCands.size 3] do
    let savedC ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (withoutRecover do
      let (gPos, gNeg) ← byCasesExpr `_vrml_abs_cond cond
      setGoals [gPos]
      unless ← tryCloseCondBranch do return false
      setGoals [gNeg]
      unless ← tryCloseCondBranch do return false
      setGoals []
      return true)
      (fun _ => pure false)
    if ok && (← getUnsolvedGoals).isEmpty then return
    savedC.restore
  throwError "vrml_abstract_loop_step: goals remain"

open Lean Meta Elab Tactic in
/-- Pure kernel-checked small-domain finite-range quantifier closer:
discharges goals involving `∀ i : Int, 0 ≤ i ∧ i < K → P i` and
`∃ i : Int, 0 ≤ i ∧ i < K ∧ P i` (plus `And`/`Iff`/`Or` combinations) when
`K` is a concrete integer constant `1 ≤ K ≤ 16`, by exhaustive linear case-split
(`i = 0 ∨ ... ∨ i = K - 1` proved by `omega`) and concrete witness search. -/
private partial def tryBoundedFiniteQuantClose (depth : Nat := 8) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  if depth == 0 then return false
  let parseSmallBound (e : Expr) : Option Nat :=
    let e := e.cleanupAnnotations
    match e.nat? with
    | some n => if n ≥ 1 && n ≤ 16 then some n else none
    | none =>
      match e.getAppFnArgs with
      | (``OfNat.ofNat, #[_, nE, _]) =>
        match nE.rawNatLit? with
        | some n => if n ≥ 1 && n ≤ 16 then some n else none
        | none => none
      | _ => none
  let tryQuick : TacticM Bool := do
    let saved ← Tactic.saveState
    let ok ← tryCatchRuntimeEx (withoutRecover do
      let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
      if (← getUnsolvedGoals).isEmpty then return true
      let _ ← rewriteTargetWithLocalEqs (cap := 800)
      let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
      if (← getUnsolvedGoals).isEmpty then return true
      let r ← tryTactic? (evalTactic (← `(tactic|
        first | vrml_rfl | assumption | trivial | vrml_fast_omega | omega)))
      return r.isSome && (← getUnsolvedGoals).isEmpty)
      (fun _ => pure false)
    if !ok then saved.restore
    return ok
  if ← tryQuick then return true
  let g ← getMainGoal
  let tgt ← g.withContext do pure (← instantiateMVars (← g.getType)).cleanupAnnotations
  if tgt.isAppOf ``And then
    let saved ← Tactic.saveState
    evalTactic (← `(tactic| apply And.intro))
    let gs ← getGoals
    let mut allOk := true
    for sg in gs do
      setGoals [sg]
      if !(← tryBoundedFiniteQuantClose depth) then
        allOk := false; break
    if allOk then setGoals []; return true
    saved.restore
    return false
  if tgt.isAppOf ``Iff then
    let saved ← Tactic.saveState
    evalTactic (← `(tactic| apply Iff.intro))
    let gs ← getGoals
    let mut allOk := true
    for sg in gs do
      setGoals [sg]
      if !(← tryBoundedFiniteQuantClose depth) then
        allOk := false; break
    if allOk then setGoals []; return true
    saved.restore
    return false
  if tgt.isArrow then
    let saved ← Tactic.saveState
    let (_, g1) ← g.intro1
    setGoals [g1]
    evalTactic (← `(tactic| try casesm* _ ∧ _))
    if ← tryBoundedFiniteQuantClose (depth - 1) then return true
    saved.restore
    return false
  if tgt.isForall && !tgt.isArrow && tgt.bindingDomain!.cleanupAnnotations.isConstOf ``Int then
    let saved ← Tactic.saveState
    let (fv, g1) ← g.intro1
    setGoals [g1]
    -- Introduce any further leading `Int` foralls and implication guards
    evalTactic (← `(tactic| ((try intros); (try casesm* _ ∧ _))))
    let curG ← getMainGoal
    let boundK? ← curG.withContext do
      let mut hasLow := false
      let mut hiK : Option Nat := none
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty := (← instantiateMVars d.type).cleanupAnnotations
        match ty.getAppFnArgs with
        | (``LE.le, #[_, _, z, x]) =>
          if x.cleanupAnnotations == mkFVar fv then
            let zc := z.cleanupAnnotations
            let isZ := zc.int? == some 0 || zc.nat? == some 0 ||
              match zc.getAppFnArgs with
              | (``OfNat.ofNat, #[_, nE, _]) => nE.rawNatLit? == some 0
              | _ => false
            if isZ then hasLow := true
        | (``LT.lt, #[_, _, x, kE]) =>
          if x.cleanupAnnotations == mkFVar fv then
            if let some k := parseSmallBound kE then hiK := some k
        | _ => pure ()
      return if hasLow then hiK else none
    if let some k := boundK? then
      let okSplit ← tryCatchRuntimeEx (withoutRecover do
        let disj ← curG.withContext do
          let x := mkFVar fv
          let mut acc ← mkEq x (← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit (k - 1)), none])
          for j in (List.range (k - 1)).reverse do
            let ej ← mkEq x (← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit j), none])
            acc := mkApp2 (mkConst ``Or) ej acc
          return acc
        let mDisj ← curG.withContext do mkFreshExprMVar disj
        setGoals [mDisj.mvarId!]
        evalTactic (← `(tactic| first | vrml_fast_omega | omega))
        if !(← getUnsolvedGoals).isEmpty then return false
        let dPrf ← instantiateMVars mDisj
        let g' ← curG.assert `_vrml_fin_cases disj dPrf
        let (cFid, g'') ← g'.intro1
        setGoals [g'']
        -- Recursively split `Or` chain and substitute `fv = j`
        let rec splitOrs (fuel : Nat) (fid : FVarId) (goalM : MVarId) : TacticM Bool := do
          if fuel == 0 then return false
          let isOr ← goalM.withContext do
            return (← instantiateMVars (← fid.getType)).cleanupAnnotations.isAppOf ``Or
          if isOr then
            let sgs ← goalM.cases fid
            for sg in sgs do
              let some nextFid := sg.fields[0]?.bind (fun e => match e with | .fvar f => some f | _ => none)
                | return false
              unless ← splitOrs (fuel - 1) nextFid sg.mvarId do return false
            return true
          else
            let gSub ← try Lean.Meta.subst goalM fid catch _ => pure goalM
            setGoals [gSub]
            let _ ← reduceStructProjections (targetOnly := true) (cap := 1000)
            evalTactic (← `(tactic| try simp only [Vermilion.Seq.index_push, Vermilion.Seq.len_push, Vermilion.Seq.len_empty, Int.reduceAdd, Int.reduceSub, Int.reduceMod, Int.reduceEq, Int.reduceLT, Int.reduceLE, if_true, if_false]))
            let _ ← rewriteTargetWithLocalEqs (cap := 1000)
            let _ ← reduceStructProjections (targetOnly := true) (cap := 1000)
            collapseInRangeEmods (allowOmega := true) (doReduceMod := false) (targetOnly := true)
            tryBoundedFiniteQuantClose (depth - 1)
        splitOrs (k + 2) cFid g'')
        (fun _ => pure false)
      if okSplit then setGoals []; return true
    saved.restore
    return false
  -- Handle `h : ∃ i : Int, ...` with concrete bound `0 ≤ i < K` in context
  let exHyp? ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).cleanupAnnotations
      if ty.isAppOf ``Exists then
        if ty.getAppArgs.size == 2 && ty.getAppArgs[0]!.cleanupAnnotations.isConstOf ``Int then
          return some d.fvarId
    return none
  if let some exFid := exHyp? then
    let saved ← Tactic.saveState
    let okEx ← tryCatchRuntimeEx (withoutRecover do
      let sgs ← g.cases exFid
      for sg in sgs do
        setGoals [sg.mvarId]
        evalTactic (← `(tactic| try casesm* _ ∧ _))
        let some iv := sg.fields[0]?.bind (fun e => match e with | .fvar f => some f | _ => none)
          | return false
        let curG ← getMainGoal
        let hiK? ← curG.withContext do
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            let ty := (← instantiateMVars d.type).cleanupAnnotations
            match ty.getAppFnArgs with
            | (``LT.lt, #[_, _, x, kE]) =>
              if x.cleanupAnnotations == mkFVar iv then
                if let some k := parseSmallBound kE then return some k
            | _ => pure ()
          return none
        let some k := hiK? | return false
        let disj ← curG.withContext do
          let x := mkFVar iv
          let mut acc ← mkEq x (← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit (k - 1)), none])
          for j in (List.range (k - 1)).reverse do
            let ej ← mkEq x (← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit j), none])
            acc := mkApp2 (mkConst ``Or) ej acc
          return acc
        let mDisj ← curG.withContext do mkFreshExprMVar disj
        setGoals [mDisj.mvarId!]
        evalTactic (← `(tactic| first | vrml_fast_omega | omega))
        if !(← getUnsolvedGoals).isEmpty then return false
        let dPrf ← instantiateMVars mDisj
        let g' ← curG.assert `_vrml_fin_ex disj dPrf
        let (cFid, g'') ← g'.intro1
        let rec splitExOrs (fuel : Nat) (fid : FVarId) (goalM : MVarId) : TacticM Bool := do
          if fuel == 0 then return false
          let isOr ← goalM.withContext do
            return (← instantiateMVars (← fid.getType)).cleanupAnnotations.isAppOf ``Or
          if isOr then
            let sgs2 ← goalM.cases fid
            for sg2 in sgs2 do
              let some nextFid := sg2.fields[0]?.bind (fun e => match e with | .fvar f => some f | _ => none)
                | return false
              unless ← splitExOrs (fuel - 1) nextFid sg2.mvarId do return false
            return true
          else
            let gSub ← try Lean.Meta.subst goalM fid catch _ => pure goalM
            setGoals [gSub]
            let _ ← reduceStructProjections (targetOnly := false) (cap := 800)
            evalTactic (← `(tactic| try simp only [Vermilion.Seq.index_push, Vermilion.Seq.len_push, Vermilion.Seq.len_empty, Int.reduceAdd, Int.reduceSub, Int.reduceMod, Int.reduceEq, Int.reduceLT, Int.reduceLE, if_true, if_false] at *))
            let _ ← rewriteLocalFieldEqs (cap := 800)
            let _ ← rewriteTargetWithLocalEqs (cap := 800)
            let _ ← reduceStructProjections (targetOnly := false) (cap := 800)
            collapseInRangeEmods (allowOmega := true) (doReduceMod := false)
            tryBoundedFiniteQuantClose (depth - 1)
        unless ← splitExOrs (k + 2) cFid g'' do return false
      setGoals []
      return true)
      (fun _ => pure false)
    if okEx then return true
    saved.restore
  -- Handle `h : A ∨ B` disjunction hypothesis (e.g. finite interval disjunction)
  let disjHyp? ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).cleanupAnnotations
      if ty.isAppOf ``Or && exprSmallEnough ty 400 then
        return some d.fvarId
    return none
  if let some dFid := disjHyp? then
    let saved ← Tactic.saveState
    let okOr ← tryCatchRuntimeEx (withoutRecover do
      let sgs ← g.cases dFid
      for sg in sgs do
        setGoals [sg.mvarId]
        evalTactic (← `(tactic| try casesm* _ ∧ _))
        unless ← tryBoundedFiniteQuantClose (depth - 1) do return false
      setGoals []
      return true)
      (fun _ => pure false)
    if okOr then return true
    saved.restore
  -- Handle existential goal `∃ i : Int, ... ∧ i < K ∧ ...` by trying witnesses `0..K-1`
  if tgt.isAppOf ``Exists && tgt.getAppArgs.size == 2 &&
     tgt.getAppArgs[0]!.cleanupAnnotations.isConstOf ``Int then
    let body := tgt.getAppArgs[1]!.cleanupAnnotations
    let mut kBound : Option Nat := none
    let mut stack : Array Expr := #[body]
    let mut steps : Nat := 0
    while !stack.isEmpty && steps < 200 && kBound.isNone do
      steps := steps + 1
      let e := stack.back!.cleanupAnnotations
      stack := stack.pop
      match e.getAppFnArgs with
      | (``LT.lt, #[_, _, lhs, kE]) =>
        if lhs.cleanupAnnotations.isBVar then
          kBound := parseSmallBound kE
      | _ => pure ()
      match e with
      | .app f a => stack := (stack.push f).push a
      | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
      | _ => pure ()
    if let some k := kBound then
      for j in List.range k do
        let savedW ← Tactic.saveState
        let wOk ← tryCatchRuntimeEx (withoutRecover do
          let wE ← g.withContext do
            mkAppOptM ``OfNat.ofNat #[some (mkConst ``Int), some (mkRawNatLit j), none]
          let sub ← g.apply (← g.withContext do mkAppOptM ``Exists.intro #[some (mkConst ``Int), some body, some wE])
          for sg in sub do
            setGoals [sg]
            let _ ← tryTactic? (evalTactic (← `(tactic| dsimp only)))
            let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
            evalTactic (← `(tactic| try simp only [Vermilion.Seq.index_push, Vermilion.Seq.len_push, Vermilion.Seq.len_empty, Int.reduceAdd, Int.reduceSub, Int.reduceMod, Int.reduceEq, Int.reduceLT, Int.reduceLE, if_true, if_false]))
            let _ ← rewriteTargetWithLocalEqs (cap := 800)
            let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
            collapseInRangeEmods (allowOmega := true) (doReduceMod := false) (targetOnly := true)
            unless ← tryBoundedFiniteQuantClose (depth - 1) do return false
          setGoals []
          return true)
          (fun _ => pure false)
        if wOk then return true
        savedW.restore
  -- Handle disjunction goal `A ∨ B`
  if tgt.isAppOf ``Or then
    for ctor in #[``Or.inl, ``Or.inr] do
      let savedO ← Tactic.saveState
      let oOk ← tryCatchRuntimeEx (withoutRecover do
        let sgs ← g.apply (mkConst ctor)
        for sg in sgs do
          setGoals [sg]
          unless ← tryBoundedFiniteQuantClose (depth - 1) do return false
        setGoals []
        return true)
        (fun _ => pure false)
      if oOk then return true
      savedO.restore
  return false

open Lean Meta Elab Tactic in
elab "vrml_bounded_fin_quant" : tactic => do
  let _ ← rewriteLocalFieldEqs (cap := 800)
  let _ ← rewriteTargetWithLocalEqs (cap := 1000)
  let _ ← reduceStructProjections (targetOnly := true) (cap := 1000)
  unless ← tryBoundedFiniteQuantClose (depth := 10) do
    throwError "vrml_bounded_fin_quant: goal remains"

open Lean Meta Elab Tactic in
/-- Fail-fast multi-goal `vrml_ladder`: runs `vrml_ladder` on each remaining
goal sequentially and stops immediately on the first failing goal (avoids
burning 2x ladder budget on both 32-bit and 64-bit `usizeMod` subgoals when
the first subgoal already fails). -/
private def runLadderFailFast : TacticM Unit := do
  let gs ← getGoals
  let mut lastWinner? : Option String := none
  for g in gs do
    setGoals [g]
    let w? ← runVrmlLadder lastWinner?
    if w?.isSome then
      lastWinner? := w?
  setGoals []

open Lean Meta Elab Tactic in
/-- Targeted prelude range/clip normalization: simplifies ONLY the target and
hypotheses that actually mention `inUnsignedRange`/`inSignedRange`/`natClip`/
`sclip`/`iteP`/`HPow`, avoiding full-context `simp at *` over huge specs. -/
private def normPreludeTargeted : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let isNormConst (n : Name) : Bool :=
    n == ``Vermilion.inUnsignedRange || n == ``Vermilion.inSignedRange ||
    n == ``Vermilion.natClip || n == ``Vermilion.sclip ||
    n == ``Vermilion.iteP || n == ``HPow.hPow
  let g ← getMainGoal
  let (ctx, simprocs, toSimp, simpTgt) ← g.withContext do
    let mut fids : Array FVarId := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        if (← instantiateMVars decl.type).cleanupAnnotations.containsConst isNormConst then
          fids := fids.push decl.fvarId
    let stgt := (← instantiateMVars (← g.getType)).cleanupAnnotations.containsConst isNormConst
    if !stgt && fids.isEmpty then
      return (← Simp.mkContext { failIfUnchanged := false } #[], (#[] : Simp.SimprocsArray), #[], false)
    let mut st : SimpTheorems := {}
    for c in #[``Vermilion.inUnsignedRange, ``Vermilion.inSignedRange,
               ``Vermilion.natClip, ``Vermilion.sclip, ``Vermilion.iteP] do
      st ← st.addDeclToUnfold c
    let mut sp : Simp.Simprocs := {}
    sp ← sp.add ``Int.reducePow true
    sp ← sp.add ``Nat.reducePow true
    return (← Simp.mkContext { failIfUnchanged := false } #[st], #[sp], fids, stgt)
  if simpTgt || !toSimp.isEmpty then
    match (← simpGoal g ctx (simprocs := simprocs) (simplifyTarget := simpTgt) (fvarIdsToSimp := toSimp)).1 with
    | none => replaceMainGoal []
    | some (_, g') => replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- Apply any broadcast lemma hints, non-plain simp arguments, targeted prelude
range/clip normalization, and symbolic `usize` handling (`splitUsize := false`
asserts non-splitting bounds in Stages 0-2; `splitUsize := true` splits 32/64
in Stage 3). -/
private def finishVrmlNorm (lemmaNames : Array Name)
    (extraStx : Array (TSyntax `Lean.Parser.Tactic.simpLemma))
    (splitUsize : Bool := true) : TacticM Unit := do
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
  normPreludeTargeted
  if (← getUnsolvedGoals).isEmpty then return
  if splitUsize then
    evalTactic (← `(tactic| try vrml_usize_facts))
  else
    assertUsizeBoundsNoSplit

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| vrml_norm [$ids,*]) => do
    if (← getUnsolvedGoals).isEmpty then return
    evalTactic (← `(tactic| try vrml_reduce_dite_pre))
    if (← getUnsolvedGoals).isEmpty then return
    let (defNames, lemmaNames, extraStx) ← partitionVrmlSimpArgs ids.getElems
    unfoldDemandDefs defNames (goalOnly := false) (maxRounds := 8)
    finishVrmlNorm lemmaNames extraStx (splitUsize := true)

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
is not). Uses 4-stage demand-driven escalation:
  0. Zero-unfold fast path (targeted prelude + unsplit `usizeMod` + struct/CF
     reduction + MP/backward-chaining + branch-join + omega/grind),
  1. Small-spec demand unfolding (≤ 250 transitive AST nodes, keeping monolithic
     specs folded, unsplit `usizeMod`),
  2. Fuel-1/2 goal-only unfolding (preserving compositional callee `ensures`),
  3. Full demand-driven unfolding + targeted `vrml_usize_facts` + fail-fast
     `vrml_ladder` under a fresh heartbeat baseline. -/
syntax "vrml" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| vrml [$ids,*]) => do
    if (← getUnsolvedGoals).isEmpty then return
    -- Pre-Stage-0 fast checks (O(1), before `vrml_norm` / `vrml_usize_facts` splits):
    -- 1. Direct hypothesis match / struct projection / trivial `True` / `rfl`
    -- under `.reducible` transparency (never unfolds `BitVec` or user spec defs!).
    let preOk ← do
      let savedPre ← Tactic.saveState
      let ok ← tryCatchRuntimeEx (withoutRecover do
        let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
        if (← getUnsolvedGoals).isEmpty then return true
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
    let tinyDefs := defNames.filter fun nm =>
      transitiveDefSizeBounded env defSet nm 26 ≤ 25
    let smallDefs := defNames.filter fun nm =>
      transitiveDefSizeBounded env defSet nm (smallThreshold + 1) ≤ smallThreshold
    let smallSet : Std.HashSet Name := smallDefs.foldl (init := {}) fun s n => s.insert n
    let hugeSet : Std.HashSet Name := defNames.foldl (init := {}) fun s n =>
      if smallSet.contains n then s
      else if transitiveDefSizeBounded env defSet n 451 > 450 then s.insert n
      else s
    let (hasAnyDef, hasLargeDef, hasLargeGoalDef, hasQuantOrChoose, hasSmallEnum, tgtHasBits) ← (← getMainGoal).withContext do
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
      let tBits := tgt.containsConst fun n =>
        n == ``Vermilion.Bits.band || n == ``Vermilion.Bits.bor ||
        n == ``Vermilion.Bits.shl || n == ``Vermilion.Bits.shr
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
      return (anyDef, largeAny, largeGoal, quantOrChoose, smallEnum, tBits)
    let opts ← getOptions
    let rungBudget := opts.get vermilion.rungBudget.name vermilion.rungBudget.defValue
    -- Shared zero-unfold pre-normalization ONCE before Stages 0–3: reduces
    -- range-guarded `dite` and prelude `inUnsignedRange`/`iteP` without
    -- unfolding any user specs or mutating `Result`/`ControlFlow` scrutinees
    -- seen by Stage 3 `vrml_datatype_cases`.
    evalTactic (← `(tactic| try vrml_reduce_dite_pre))
    if (← getUnsolvedGoals).isEmpty then return
    normPreludeTargeted
    if (← getUnsolvedGoals).isEmpty then return
    -- For `?`-operator `ControlFlow` functions (e.g. 4-level page-table walks)
    -- and `checked_add`/`Option`-`ite` chains (`scan_pt_note_stream`,
    -- `collect_and_validate_pt_loads`), reduce struct projections and algebraic
    -- `ControlFlow`/`Option` `ite`s ONCE before Stages 0–3.
    let hasControlFlowPre : Bool ← (← getMainGoal).withContext do
      if hugeSet.isEmpty then return false
      let isCfOrOptIte (e : Expr) : Bool :=
        e.containsConst (fun n => match n with
          | .str _ s => s == "ControlFlow" || s == "is_Break" || s == "is_Continue"
          | _ => false) ||
        (e.containsConst (fun n => n == ``ite || n == ``dite) &&
         e.containsConst (fun n => match n with
           | .str _ s => s == "is_Some" || s == "is_None" || s == "get_Some__0"
           | _ => false))
      if isCfOrOptIte (← instantiateMVars (← getMainTarget)) then return true
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if isCfOrOptIte (← instantiateMVars decl.type) then
          return true
      return false
    if hasControlFlowPre then
      let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
      if (← getUnsolvedGoals).isEmpty then return
      let _ ← reduceTryControlFlow (cap := 3000)
      if (← getUnsolvedGoals).isEmpty then return
    if hasAnyDef then
      -- Stage 0 (Fuel 0): Zero-unfold compositional fast path (unsplit `usizeMod`,
      -- struct/`?` CF reduction, short-circuit prop propagation, MP/backward-chaining,
      -- branch-join split, omega/grind).
      let saved0 ← Tactic.saveState
      let stage0Ok ← do
        let cap0 := min rungBudget 1200
        let heartbeats ← IO.getNumHeartbeats
        tryCatchRuntimeEx (withoutRecover do
          withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := heartbeats, maxHeartbeats := (cap0 * 16) * 1000 }) do
            if !hasControlFlowPre then
              let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
              if (← getUnsolvedGoals).isEmpty then return true
              let _ ← reduceTryControlFlow (cap := 2500)
              if (← getUnsolvedGoals).isEmpty then return true
            assertUsizeBoundsNoSplit
            let _ ← normalizeImpFalse
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            let _ ← propagateBarePropHypsTargeted (cap := 1000)
            if (← getUnsolvedGoals).isEmpty then return true
            let _ ← fireExactHypMP
            let _ ← fireChooseSpecMP
            let _ ← normalizeImpFalse
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            if (← getUnsolvedGoals).isEmpty then return true
            let _ ← rewriteLocalFieldEqs (cap := 800)
            let _ ← rewriteTargetWithLocalEqs (cap := 1000)
            let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
            if (← getUnsolvedGoals).isEmpty then return true
            if ← tryCloseAllBounded (min rungBudget 3500) (← `(tactic| all_goals vrml_abstract_close)) then
              return true
            if ← tryCloseAllBounded cap0 (← `(tactic| all_goals (first | vrml_fast_omega | omega))) then
              return true
            if ← tryBranchJoinClose (cap := min (rungBudget * 2) 8000) then
              if (← getUnsolvedGoals).isEmpty then return true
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
        let cap1 := min rungBudget (if hasLargeGoalDef then 1200 else 1500)
        let stage1Ok ← tryCatchRuntimeEx (withoutRecover do
          let heartbeats ← IO.getNumHeartbeats
          withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := heartbeats, maxHeartbeats := (cap1 * 10) * 1000 }) do
            if !tinyDefs.isEmpty then
              unfoldDemandDefs tinyDefs (goalOnly := false) (maxRounds := 2) (roundBudget := 3000) (maxCtxNodes := 75000)
            unfoldDemandDefs smallDefs (goalOnly := false) (maxRounds := 3) (roundBudget := 4000) (maxCtxNodes := 75000)
            finishVrmlNorm lemmaNames extraStx (splitUsize := false)
            if (← getUnsolvedGoals).isEmpty then return true
            let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
            if (← getUnsolvedGoals).isEmpty then return true
            if !hasControlFlowPre then
              let _ ← reduceTryControlFlow (cap := 2000)
              if (← getUnsolvedGoals).isEmpty then return true
            let _ ← normalizeImpFalse
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            let _ ← propagateBarePropHypsTargeted (cap := 1000)
            if (← getUnsolvedGoals).isEmpty then return true
            let _ ← fireExactHypMP
            let _ ← fireChooseSpecMP
            let _ ← normalizeImpFalse
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            if (← getUnsolvedGoals).isEmpty then return true
            let _ ← rewriteLocalFieldEqs (cap := 1000)
            let _ ← rewriteTargetWithLocalEqs (cap := 1000)
            let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
            if (← getUnsolvedGoals).isEmpty then return true
            if ← tryCloseAllBounded cap1 (← `(tactic| all_goals vrml_abstract_close)) then
              return true
            if ← tryCloseAllBounded cap1 (← `(tactic| all_goals (first | vrml_fast_omega | omega))) then
              return true
            -- Collapse in-range `%`/`emod` + nonzero `Vermilion.emod` on target for page-alignment arithmetic
            let tgtHasMod1 ← (← getMainGoal).withContext do
              return (← instantiateMVars (← getMainTarget)).containsConst fun n =>
                n == ``HMod.hMod || n == ``Vermilion.emod
            if tgtHasMod1 then
              collapseInRangeEmods (allowOmega := true) (doReduceMod := false) (targetOnly := true)
              if (← getUnsolvedGoals).isEmpty then return true
              let _ ← tryTactic? (evalTactic (← `(tactic| try simp (disch := vrml_side_omega) only [Vermilion.emod_of_ne_zero] at *)))
              if (← getUnsolvedGoals).isEmpty then return true
              if ← tryCloseAllBounded cap1 (← `(tactic| all_goals (first | vrml_fast_omega | omega))) then
                return true
            if ← tryBranchJoinClose (cap := min (rungBudget * 2) 6000) then
              if (← getUnsolvedGoals).isEmpty then return true
            let postBits ← (← getMainGoal).withContext do
              let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
              return tgt.containsConst fun n =>
                n == ``Vermilion.Bits.band || n == ``Vermilion.Bits.bor ||
                n == ``Vermilion.Bits.shl || n == ``Vermilion.Bits.shr || n == ``Vermilion.Bits.bxor
            if tgtHasBits || postBits then
              if ← tryCloseAllBounded 1000 (← `(tactic| all_goals (subst_vars; vrml_eval_bits))) then
                return true
              if ← tryCloseAllBounded (min rungBudget 3000) (← `(tactic| all_goals vrml_bitvec_arith)) then
                return true
            for tac in #[
              ← `(tactic| all_goals grind),
              ← `(tactic| all_goals simp_all)
            ] do
              if ← tryCloseAllBounded (min rungBudget 1000) tac then
                return true
            if hasSmallEnum then
              if ← tryCloseAllBounded cap1 (← `(tactic| all_goals vrml_datatype_cases)) then
                return true
            if hasQuantOrChoose then
              let tgtIsForall1 ← (← getMainGoal).withContext do
                let t := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
                return t.isForall && !t.isArrow
              if tgtIsForall1 then
                if ← tryCloseAllBounded (min rungBudget 2500) (← `(tactic| all_goals vrml_abstract_loop_step)) then
                  return true
              if ← tryCloseAllBounded (min rungBudget 2000) (← `(tactic| all_goals vrml_quant_saturate)) then
                return true
            return false)
          (fun _ => pure false)
        if stage1Ok && (← getUnsolvedGoals).isEmpty then
          return
        saved1.restore
      -- Stage 2 (Fuel-1 goal-driven unfolding): ONLY when the goal mentions a
      -- large spec, unfold target specs by 1 step (keeping inner sub-specs
      -- folded), rewrite the target with local spec equalities (`spec_elf_* = Some ...`),
      -- reduce accessors, and close compositionally under a tight heartbeat cap.
      if hasLargeGoalDef then
        let saved2 ← Tactic.saveState
        let isLarge2 : Bool ← (← getMainGoal).withContext do
          return decide ((← getLCtx).decls.size ≥ 85)
        let cap2 := min rungBudget (if isLarge2 then 1500 else 2000)
        let stage2Ok ← tryCatchRuntimeEx (withoutRecover do
          let heartbeats ← IO.getNumHeartbeats
          withTheReader Core.Context (fun ctx =>
            { ctx with initHeartbeats := heartbeats, maxHeartbeats := (cap2 * 8) * 1000 }) do
            unfoldDemandDefs defNames (goalOnly := true) (maxRounds := 1) (roundBudget := 4000) (maxCtxNodes := 75000) (targetOnly := false)
            if !tinyDefs.isEmpty then
              unfoldDemandDefs tinyDefs (goalOnly := true) (maxRounds := 2) (roundBudget := 2500) (maxCtxNodes := 75000) (targetOnly := false)
            finishVrmlNorm lemmaNames extraStx (splitUsize := false)
            if (← getUnsolvedGoals).isEmpty then return true
            let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
            if (← getUnsolvedGoals).isEmpty then return true
            if !hasControlFlowPre then
              let _ ← reduceTryControlFlow (cap := 1500)
              if (← getUnsolvedGoals).isEmpty then return true
            let _ ← normalizeImpFalse
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            let _ ← fireExactHypMP
            let _ ← fireChooseSpecMP
            evalTactic (← `(tactic| try casesm* _ ∧ _))
            if (← getUnsolvedGoals).isEmpty then return true
            collapseInRangeEmods (allowOmega := false) (doReduceMod := false)
            if (← getUnsolvedGoals).isEmpty then return true
            let _ ← rewriteTargetWithLocalEqs (cap := 1000)
            let _ ← reduceStructProjections (targetOnly := true) (cap := 800)
            if (← getUnsolvedGoals).isEmpty then return true
            for tac in #[
              ← `(tactic| all_goals vrml_abstract_close),
              ← `(tactic| all_goals (first | vrml_fast_omega | omega)),
              ← `(tactic| all_goals grind),
              ← `(tactic| all_goals simp_all)
            ] do
              if ← tryCloseAllBounded cap2 tac then
                return true
            if hasSmallEnum then
              if ← tryCloseAllBounded cap2 (← `(tactic| all_goals vrml_datatype_cases)) then
                return true
            if hasQuantOrChoose then
              if ← tryCloseAllBounded cap2 (← `(tactic| all_goals vrml_quant_saturate)) then
                return true
            return false)
          (fun _ => pure false)
        if stage2Ok && (← getUnsolvedGoals).isEmpty then
          return
        saved2.restore
    -- Stage 3: Full bounded demand-driven unfolding + fail-fast full ladder under
    -- a fresh heartbeat baseline.
    let isHeavyStage3 ← do
      match ← getGoals with
      | g :: _ =>
        let hCnt ← g.withContext do
          let mut n := 0
          for d in ← getLCtx do unless d.isImplementationDetail do n := n + 1
          return n
        pure (decide (hCnt ≥ 85))
      | [] => pure false
    let heartbeats ← IO.getNumHeartbeats
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := heartbeats,
                 maxHeartbeats := max ctx.maxHeartbeats (200000 * 1000) }) do
      if hasLargeDef && !smallDefs.isEmpty then
        unfoldDemandDefs smallDefs (goalOnly := false) (maxRounds := 3) (roundBudget := max (rungBudget * 2) 8000) (maxCtxNodes := 60000)
      unfoldDemandDefs defNames (goalOnly := false) (maxRounds := if isHeavyStage3 then 4 else 6)
        (roundBudget := if isHeavyStage3 then min (max (rungBudget * 2) 6000) 6000 else max (rungBudget * 2) 8000)
        (maxCtxNodes := if !hugeSet.isEmpty then 60000 else 90000)
        (skipLargeInUnivHyps := hugeSet)
      finishVrmlNorm lemmaNames extraStx (splitUsize := true)
      if (← getUnsolvedGoals).isEmpty then return
      if !isHeavyStage3 && hasQuantOrChoose then
        let tgtHasQuant3 ← do
          match ← getGoals with
          | g :: _ =>
            g.withContext do
              let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
              return (t.isForall && !t.isArrow) || t.isAppOf ``Exists || t.isAppOf ``Iff
          | [] => pure false
        if tgtHasQuant3 then
          if ← tryCloseAllBounded (min rungBudget 3500) (← `(tactic| all_goals vrml_bounded_fin_quant)) then
            return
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
  -- Close vacuous `Err` early-return postconditions and zero-unfold `Seq.empty`
  -- obligations (e.g. `s.len = 0 → s = Seq.empty`) before spending recursive
  -- spec unfolding rounds on `scan_pt_note_stream` / `find_unique_*`.
  if ← tryCloseVacuousErrReturn then return
  let tgtHasEmpty ← do
    match ← getGoals with
    | g :: _ => g.withContext do
      return (← instantiateMVars (← g.getType)).containsConst (· == ``Vermilion.Seq.empty)
    | [] => pure false
  if tgtHasEmpty then
    if ← tryCloseAllBounded 35000 (← `(tactic| all_goals vrml_abstract_close)) then return
  -- Unwrap `(tacticSeq)` / `(paren (tacticSeq))` into `(prefixTacs, lastTac)` so
  -- duplicate post-unfold goal states (e.g. `iterate 2 (try rw ...)` == `iterate 1`
  -- == 0 unfolds) never re-run `vrml [...]` 2x–3x on identical failing goals!
  let rec extractSeqTacs (fuel : Nat) (s : Syntax) : Array Syntax :=
    match fuel with
    | 0 => #[s]
    | fuel + 1 =>
      match s.getKind with
      | ``Lean.Parser.Tactic.tacticSeq =>
        if s.getNumArgs > 0 then extractSeqTacs fuel s[0] else #[s]
      | ``Lean.Parser.Tactic.tacticSeq1Indented =>
        if s.getNumArgs > 0 then
          let items := s[0].getSepArgs
          if items.size == 1 then extractSeqTacs fuel items[0]!
          else items
        else #[s]
      | ``Lean.Parser.Tactic.tacticSeqBracketed =>
        if s.getNumArgs ≥ 2 then
          let items := s[1].getSepArgs
          if items.size == 1 then extractSeqTacs fuel items[0]!
          else items
        else #[s]
      | ``Lean.Parser.Tactic.paren =>
        if s.getNumArgs ≥ 2 then extractSeqTacs fuel s[1] else #[s]
      | _ => #[s]
  -- Prefer plain zero-unfold alternatives first so VCs that close without
  -- recursive spec unfolding finish immediately without burning `iterate 2`
  -- heartbeats first.
  let orderedAlts := alts
  let (hypCntFirst, ctxBigFirst) ← do
    match ← getGoals with
    | g :: _ =>
      let n ← g.withContext do
        let mut n := 0
        for d in ← getLCtx do unless d.isImplementationDetail do n := n + 1
        return n
      let big := decide ((← goalCtxSizeCapped g 6000) ≥ 6000)
      pure (n, big)
    | [] => pure (0, false)
  let isHeavyFirst := hypCntFirst ≥ 85
  let isMedFirst := hypCntFirst ≥ 85 && ctxBigFirst
  let baseOpts ← getOptions
  let curRung := baseOpts.get vermilion.rungBudget.name vermilion.rungBudget.defValue
  let curSat := baseOpts.get vermilion.saturateBudget.name vermilion.saturateBudget.defValue
  let goalSig : TacticM (Option (Expr × Nat)) := do
    match ← getGoals with
    | g :: _ =>
      g.withContext do
        let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
        return some (tgt, (← getLCtx).decls.size)
    | [] => return none
  let mut seenSigs : Array (Expr × Nat) := #[]
  -- Like core `first`: every alternative but the last runs without error
  -- recovery, so its failure is a real exception rather than a logged
  -- error plus an abort (which rolling back the state would silence). The
  -- last runs normally, so its error is the one reported.
  for alt in orderedAlts.pop do
    let saved ← Tactic.saveState
    let heartbeats ← IO.getNumHeartbeats
    let items := extractSeqTacs 6 alt
    let sigRef ← IO.mkRef (none : Option (Expr × Nat))
    let altOpts :=
      if isHeavyFirst && items.size ≥ 2 && seenSigs.size ≥ 2 then
        (baseOpts.set vermilion.saturateBudget.name (min curSat 5000)).set
          vermilion.rungBudget.name (min curRung 2000)
      else if isMedFirst && items.size ≥ 2 && seenSigs.size ≥ 1 then
        (baseOpts.set vermilion.saturateBudget.name (min curSat 25000)).set
          vermilion.rungBudget.name (min curRung 3000)
      else baseOpts
    let altMaxHb : Option Nat :=
      if isHeavyFirst && items.size ≥ 2 then some (45000 * 1000) else none
    let closed ← tryCatchRuntimeEx (withoutRecover do
      withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := heartbeats,
                   options := altOpts,
                   maxHeartbeats := match altMaxHb with | some hb => min ctx.maxHeartbeats hb | none => ctx.maxHeartbeats }) do
        if items.size ≥ 2 then
          for pref in items.pop do
            evalTactic pref
            if (← getUnsolvedGoals).isEmpty then return true
          let sig? ← goalSig
          sigRef.set sig?
          if let some sig := sig? then
            if seenSigs.any (· == sig) then
              throwError "vrml_first: duplicate post-prefix goal state"
          evalTactic items.back!
          unless (← getUnsolvedGoals).isEmpty do
            throwError "vrml_first: alternative left goals open"
          return true
        else
          let sig? ← goalSig
          sigRef.set sig?
          if let some sig := sig? then
            if seenSigs.any (· == sig) then
              throwError "vrml_first: duplicate goal state"
          evalTactic alt
          unless (← getUnsolvedGoals).isEmpty do
            throwError "vrml_first: alternative left goals open"
          return true)
      (fun _ => do
        saved.restore
        pure false)
    if closed then return
    if let some sig ← sigRef.get then
      unless seenSigs.any (· == sig) do seenSigs := seenSigs.push sig
  let lastAlt := orderedAlts.back!
  let lastItems := extractSeqTacs 6 lastAlt
  let heartbeats ← IO.getNumHeartbeats
  let lastOpts :=
    if seenSigs.size ≥ 2 then
      (baseOpts.set vermilion.saturateBudget.name (min curSat 5000)).set
        vermilion.rungBudget.name (min curRung 2000)
    else if isMedFirst && lastItems.size ≥ 2 && seenSigs.size ≥ 1 then
      (baseOpts.set vermilion.saturateBudget.name (min curSat 30000)).set
        vermilion.rungBudget.name (min curRung 3000)
    else baseOpts
  withTheReader Core.Context (fun ctx =>
    { ctx with initHeartbeats := heartbeats, options := lastOpts }) do
    if lastItems.size ≥ 2 then
      for pref in lastItems.pop do
        evalTactic pref
        if (← getUnsolvedGoals).isEmpty then return
      if let some sig ← goalSig then
        if seenSigs.any (· == sig) then
          throwError "vrml_first: all distinct unfolding states failed"
      evalTactic lastItems.back!
    else
      if let some sig ← goalSig then
        if seenSigs.any (· == sig) then
          throwError "vrml_first: all distinct unfolding states failed"
      evalTactic lastAlt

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
