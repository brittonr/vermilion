# What you trust when Vermilion says "verified"

Vermilion expresses verification obligations as Lean theorem statements.
A successful result requires kernel-checked proofs for every in-scope
obligation and required evidence, with no unresolved holes. Automation and
interactive proofs both produce terms for the kernel to check.

The translation, embedding conventions, and checking/reporting path remain
trusted. This document enumerates their responsibilities and the evidence
for them. The planned foundational VC generator would discharge part of the
translation trust; [the normative VC policy](vcgen.md) specifies its
soundness obligations.

## The trusted computing base

Everything between the Rust source and the Lean kernel, from larger to
smaller trust surface (kept in step with
[DESIGN.md](../DESIGN.md#trusted-computing-base)):

1. **The pinned Verus front/middle end** — elaboration, mode checking,
   VC *placement* (which asserts exist, where overflow checks go). Verus
   is also the differential oracle, so bugs here are shared with Verus
   rather than introduced by Vermilion.
2. **The Rust lowering** (`vermilion_direct/src/lower.rs`) — the
   semantic translation of pre-poly SST to the neutral model:
   SSA/spec-let substitution, callee-contract substitution, type facts,
   branch joins, loop havoc sets, prophecy resolution, trait dispatch.
   *The largest Vermilion-specific trusted component* — the sections
   below are, in essence, its assumption ledger. Mitigations: the
   fail-closed principle, and the differential gate.
3. **The Lean generator** (`Vermilion.Ir`) — IR parsing and the
   syntactic assembly of obligation statements, following the normative
   policy in [docs/vcgen.md](vcgen.md). Mechanical, but today
   unverified; the roadmap replaces it with a foundational generator.
4. **The Lean prelude conventions** (`Vermilion.Prelude`) — the shallow
   embedding choices summarized in the next section. User spec fns are
   *not* part of this surface: they are ordinary Lean definitions the
   kernel checks.
5. **Lean's kernel and the axioms used by each proof.** The `smt` tactic
   uses cvc5 with reconstruction (`trust := false`); solver output becomes
   a Lean proof term checked by the kernel. Reconstruction does not establish
   that imported theorems are axiom-free: dependency assumptions require a
   separate axiom audit.
6. **Checking and reporting**: `vrml_check`, the runners, and `vrml_sync`
   must select all required obligations, check the current statements and
   proof twins, reject unresolved evidence and proof holes, and propagate
   failures. These components cannot change the kernel's logical rules, but
   a bug can skip a check or report success without an accepted proof.
   Proof twins are therefore not accepted because they *compile*: the twin
   check (`vrml_check --twin-check`, which the fast path also uses) runs
   each twin with a trailing `#vrml_audit`, which fails unless every
   `@[vrml_obligation]`/`@[vrml_evidence]` declaration depends only on
   `propext`, `Classical.choice` and `Quot.sound` — rejecting `sorry` and
   `admit`, user `axiom`s reached through helper lemmas, and
   `native_decide`. `vrml_sync` additionally refuses a twin block whose
   theorem text differs from the generated declaration (restoring the
   generated statement), so a matching marker hash is never taken as
   evidence for an edited statement (issue #1). `vrml_worker`, which
   elaborates a run's files against one imported environment, belongs to
   this layer: it runs Lean's ordinary frontend (each declaration is
   kernel-checked as under `lean <file>`), and any file it fails to account
   for makes `vrml_check` fall back to one `lean` process per file rather
   than report success.

The kernel checks a proof of the particular statement it receives, under
that proof's axioms. It does not establish that the statement corresponds to
the source, that every required obligation was checked, or that the reported
verdict reflects those checks. A failed tactic or `sorry` must therefore be
rejected by the checking/reporting path before success is reported.

The [August checker investigation](../logs/2026-08-19-lean-4.33-veil-removal.md#5b-a-false-green-in-the-acquisition-path-and-its-blast-radius)
exposed this distinction: a missing checker executable produced no diagnostic
records, and the whole-crate runner incorrectly treated the empty result as
success. The runner was corrected, but the incident invalidated earlier
success claims; a fresh complete receipt is required for the affected study.

Verus's Z3 results are used for baselines and differential comparisons, not
as evidence for the Lean verdict. Proof-search tactics need not be trusted
when their output is checked by the kernel. Generated files and cached
results are artifacts whose completeness and freshness the checker must
validate.

The rest of this page enumerates the *semantic assumptions* components
1–4 make — the specific claims a reviewer (or the future foundational
generator) must accept or discharge.

## The fail-closed principle

Unsupported constructs receive explicit source-mapped refusal diagnostics.
Per-function isolation lets supported siblings continue; a refused function
is never counted as verified. Fully refused inputs abort without emitting
logical obligations. There are **no identity
catch-alls**: unary operators, statement forms, expression forms, binder
forms, and IR heads all dispatch explicitly (audited 2026-07-13 after a
fail-open `UnaryOpr` catch-all was found and removed — `Box`/`Unbox`/
`CustomErr` are the only deliberate identities, being coercions and
diagnostic wrappers with no semantics in a natively-typed embedding).

The same audit standard found and fixed a scoping leak: `assert … by`
blocks (Verus's `DeadEnd`) were lowered transparently, so an `assume`
inside the block leaked into the continuation — accepting programs
Verus rejects. Proof blocks now lower to the `(scope …)` check-and-
discard construct (rule `(SCOPE)` in [docs/vcgen.md](vcgen.md)), and
the differential case `c87_assertby_assume_scoped` pins the fix: the
leaked-assume program must fail in both verifiers.

## Annotation-preserving external sources

The SHA-3 case study makes a separate source-identity claim before making a
verification claim. `vrml_source_guard` compares every verification-side Rust
file with its pinned pristine counterpart after erasing balanced, typed
annotation regions, then requires equal Rust token streams. Cargo/toolchain
metadata and non-Rust upstream sources remain byte-identical, and every
upstream Rust path must remain present. Only colocated Lean artefacts under
`verification/src/generated/` and `verification/src/proofs/` are excluded
from source inventory.

Erased verification-only impls are fail-closed: they may define only a closed
`View::view` or `IndexSpecImpl::index_req`; an ordinary or executable method is
rejected. This guard is conventional trusted tooling, not a kernel theorem:
its eight unit tests and the pinned Git blob checks mitigate mistakes in its
region parser and token comparison. It establishes unchanged executable Rust,
not functional correctness. The latter is claimed only for functions whose
Lean obligations and proof twins pass without `sorry`.

## Embedding conventions (prelude)

- Every IR integer is a Lean `Int`, but a term with no `Int`-typed leaf is
  elaborated at Lean's default numeral type, `Nat`, where `0 - 1 = 0`. The
  renderer (`Print.lean`, issue #22) therefore ascribes `: Int` (a) to every
  maximal literal-only subterm containing a subtraction, wherever it occurs,
  and (b) to the left operand of every subtraction neither of whose operands
  is certainly `Int` (`Expr.surelyInt`: a variable, a negative literal, an
  `Int`-typed prelude function, or arithmetic over
  one). Without them, literal-only comparisons, constructor fields,
  generic-struct fields and generic spec-fn results were false acceptances
  (c204-c213), and dalek-lite's `lemma_p_is_odd` had a vacuous obligation.
  Statement hashes are computed without these anchors, so moving them never
  orphans a twin proof.
- Machine integers of every width embed as Lean `Int` with **explicit
  range facts** (`inUnsignedRange`/`inSignedRange`); `bool` embeds as
  `Prop`. Overflow is a proof obligation at the producing site; ranges
  are hypotheses at value-introduction sites (below). VIR `Clip` is not
  erased: `nat` saturates at zero, unsigned widths reduce modulo `2^w`,
  and signed widths use the corresponding two's-complement representative.
  This matters even when ordinary checked arithmetic has a paired range
  assertion: explicit `verus_builtin::{add,sub,mul}` operations can be
  wrapping. c144/c145 pin `u32` multiplication in both directions. `char`
  clips fail closed rather than approximating the Unicode scalar-value gap.
  **Deliberate divergence from Verus (issue #17):** Verus constrains the
  value of an `as` cast only for in-range operands, so it cannot prove the
  value of an out-of-range cast (`(-1i64) as u8 == 255`, `0xffff_ffffu64 as
  i32 == -1`) or of a negative `int as nat` (Vermilion: `0`). Vermilion
  lowers every `Clip` exactly, which is Rust's actual semantics for exec
  casts and one fixed model of the value Verus leaves free for ghost
  `as nat`. Likewise, shifts close without `by (bit_vector)` because the
  prelude defines them arithmetically. The differential corpus pins each
  one with the `// expect: lean-only pass` header (c200-c203, plus the
  false-cast control c204); `run_differential.py` and
  `differential_soundness.py` exempt exactly those cases from the
  false-acceptance check. The other known accepting-direction divergence is
  the concrete off-domain collection models (issue #19, below).
- `ediv`/`emod` agree with Verus's Euclidean division and are **opaque at
  divisor zero** (an arbitrary, unconstrained value — mirroring SMT's
  underspecification, so nothing can be proved about `x / 0` or `x % 0` on
  either side). They use separate opaque functions (`divZero`, `modZero`),
  so even `x % 0 = x` is unprovable (issue #4).
- Spec conditionals over values use `iteP`, which takes explicit
  `[Decidable guard]` evidence; `Seq` is a Lean `List`, `Set` a `Finset`,
  `Multiset` a Mathlib `Multiset` — all with
  genuinely extensional equality. `Map` is a finite domain plus a
  **total** lookup; see "Equality" below for the one place this bites.
- **Concrete off-domain values (deliberate strengthening, issue #19).**
  Verus leaves these values unspecified; the models are ordinary
  computable definitions that fix them:
  - `Seq.index s i` out of range is `default` (`0` for `Int`);
  - `Seq.subrange s i j` off range is the `List` slice
    `(s.drop i).take (j - i)`, so a reversed range is `[]`;
  - `Seq.update s i x` with `i < 0` is `s`;
  - `Map.index m k` off the domain is whatever the constructing operations
    stored (`default` for `Map.empty`, the old value under `Map.insert`);
  - out-of-range recursive spec fns return `default` (below). Wrong-variant
    field reads used to return `default` too, and automation proved
    `None::<int>.unwrap() == 0`; they now return the opaque
    `Vermilion.unspecified` (c223-c225).

  The automated ladder does not unfold the models, so differential
  verdicts agree; but an interactive twin proof can establish such a fact
  (`index s (-1) = 0`), and Verus cannot. Nothing executable is affected:
  exec indexing checks bounds. `tests/off_domain_models.lean` pins each
  fact, so making one opaque (the route `emod` took for `x % 0`, #4) is a
  visible, deliberate change. These, the exact casts and shifts above, and
  nonlinear arithmetic (Lean's `nlinarith`/`grind` rungs close products
  that Verus only proves under `by (nonlinear_arith)`) are the known places
  where Lean can accept what Verus rejects; each is a strengthening of a
  fact that is true, not a false acceptance.

## Lean typeclass evidence at the Verus boundary

Verus/Rust `bool` is always executable, but the shallow embedding represents
it as Lean `Prop`. A bare binder `p : Prop` therefore does not itself provide
the `Decidable p` dictionary needed to elaborate `iteP p a b`. Vermilion does
not silently install a global classical instance. The Lean generator derives
a first-class `typeclass_evidence` obligation, emitted after spec definitions
as a local instance in per-file mode or a shared imported `Evidence.lean`
instance in per-function mode, tracked in the manifest/twin like a logical VC.

The generated copy carries a conspicuous `sorry` so downstream VCs can be
checked *contingently*. This does not make a verification succeed:
`vrml_check` reports the unresolved evidence at its Rust span,
`vrml_sync --probe` rejects the twin, and `--fail-on-sorry` remains red. The
final success path kernel-checks the complete twin, including the evidence
term before every theorem that consumes it. For the Rust-bool bridge the
current twins make the classical choice explicit:

```lean
exact Classical.propDecidable p
```

This dictionary uses Lean's standard classical axioms, including choice;
it introduces no project-specific axiom. The kernel checks the term under
those axioms. Classical reasoning is also used by `chooseSpec` and by the
explicit `open Classical in` / `noncomputable` fallback for spec definitions
with opaque proposition guards. Evidence instances do not retroactively
supply those earlier definitions. See the
[typeclass-evidence policy](vcgen.md#typeclass-evidence-obligations). For each supported evidence producer, the trusted part is the
generator's **evidence-demand analysis and placement**—that it finds every
matching dictionary needed by rendered terms and does not accidentally use a
placeholder in a reported-success path. The initial theorem-layer
`Decidable` producer is guarded by
[c139](../tests/differential/c139_bool_ite_evidence_ok.rs) /
[c140](../tests/differential/c140_bool_ite_evidence_wrong.rs) plus
[`scripts/test_typeclass_evidence.sh`](../scripts/test_typeclass_evidence.sh);
general producer completeness remains a proof obligation of the planned
foundational generator (`docs/vcgen.md`).

## Type facts (the `typ_invariant` analogue)

At every value-introduction site — parameters, call results, branch
joins, loop havoc symbols, prophecy futures, quantifier binders — the
value's type contributes hypotheses: scalar ranges; quantified element
facts for `Seq`/`Vec`, `Set`/`Multiset`, and `Map` values at contained
keys; datatype field facts through the accessors, recursively and
generic-instantiated.

- **Assumption:** these facts are *no stronger than* Verus's own
  `has_type` axioms for the same type — Verus assumes exactly the same
  about every well-typed value.
- Datatype field facts are emitted **unguarded** (no `is_variant`
  condition). A wrong-variant accessor returns the opaque
  `Vermilion.unspecified tag` (one constant per accessor), so an unguarded
  fact is an assumption about that constant. It is consistent: every
  emitted fact holds of `default` (integer defaults are `0`, in every
  range; container defaults are empty, so element facts are vacuous;
  datatype defaults recurse), so interpreting the constant as `default`
  satisfies all of them at once. This is also Verus's own reading: its
  type invariants hold of every value of the field's type, including an
  unspecified wrong-variant read.

## Mutable references (prophecy, resolved at lowering)

`&mut T` is lowered by resolving Verus's prophecy encoding at
translation time: the environment tracks the current referent, `old(x)`
on an own parameter is the entry binder, `assume has_resolved(x)`
snapshots the borrow's future, call-site futures are fresh symbols
constrained only by callee `ensures`.

A snapshot is path state, scoped like the environment it was read from.
Verus resolves a borrow once per path — each arm of an `if`/`else` (or
`match`) carries its own `has_resolved` — so at a branch join a borrow
both arms resolved takes the joined current value, and one that only a
single arm resolved (the arm returned, or the borrow is still live on
the other path) is unresolved again. Snapshots taken inside a loop body
or a discarded scope end with it.

- **Assumptions** (all properties of Verus's own SST generation, valid
  for the sequential fragment its borrow checking guarantees):
  `has_resolved` marks the end of the borrow (no writes after it — which
  is also why each arm's snapshot is that arm's final referent value,
  the value the environment join merges); the
  two-phase borrow shape (temp definition, prophecy writeback before the
  call) is as emitted today; reference-typed temporaries only alias, and
  every other reference-valued assignment fails closed.
- **Markers on values that are not references.** Verus resolves every
  value it drops or moves, and guards a variant's payload by the variant
  test: the residual of `?` arrives as `tmp is Break ==>
  has_resolved(tmp->Break_0)`, and an owned loop operand is resolved at
  the loop head. Only a `&mut` carries a prophecy, so these assumptions
  are left out, which is always sound. A guarded marker on a `&mut`
  stays outside the fragment.
- **A binding made in one arm only** is visible after the branch exactly
  when the other arm cannot reach the join (it returned): the `?`
  desugaring binds its `Continue` payload in the arm that falls through
  and reads it afterwards. Otherwise such a binding stays arm-local.
- **`?` passing an error through unconverted.** vstd states the
  conversion as the uninterpreted `spec_from::<S, T>(value, ret)` and
  gives it one axiom in the always-on default group, `spec_from::<T,
  T>(t, s) ==> t == s`. Where the two Rust types are equal the
  application lowers to its conjunction with that equality — equivalent
  under the axiom, in any position. The axiom is vstd's (`admit` in its
  body); it is trusted here exactly as there.
- **Guards:** differential cases c73–c77, including `ensures
  *final(x) == *old(x)` with a mutating body and a havocked caller
  assert — both must fail in *both* verifiers. c244–c247 pin the
  per-path resolution: writes in the arms of an `if`/`else` and a
  `match` with true postconditions (c244), a postcondition that holds of
  the `else` arm only (c245), and `final(x)` asserted after a join (c246)
  and after an arm that returned (c247) — the three negatives must fail
  in both verifiers. c252–c256 pin `?`: datatype and integer error
  payloads with postconditions on both exits (c252, c255), a false claim
  about `final(x)` on the early return (c253), a wrong error value (c254)
  — both negatives must fail in both verifiers — and an owned operand
  resolved in a `while` condition (c256). c266–c269 compare a two-`&mut`
  `let … else` with a guarded `?` residual and reject unchanged-on-`Err`
  claims after an increment or a vector push. c276/c277 use a helper's
  `Result` in a `match` arm and reject an increment claimed on an untouched
  error path.

## Range `for` loops (specialized at lowering)

`for i in lo..hi { body }` desugars in Verus to a break-shaped loop
driving a ghost `VerusForLoopWrapper<Range<_>>` whose specifications
(prophetic spec fns, `call_ensures` existentials, broadcast groups) sit
outside the sequential fragment. The lowering recognizes exactly that
canonical desugaring and replaces it with the equivalent integer loop:
entry checks the user invariants at `ite(lo ≤ hi, lo, arb)`, iterations
assume `lo ≤ i < hi`, the back edge re-checks at `i + 1` with the
remaining count `hi − i` as the measure, and the exit instance sits at
`ite(lo ≤ hi, hi, arb)`.

- **Assumptions** (each pinned to the vstd definitions for `Range`):
  `peek(lo..hi, k) = if 0 ≤ k ≤ hi−lo { Some(lo+k) } else { None }` with
  an *inclusive* guard, so the exit instance evaluates at `hi`;
  `remaining` is the arithmetic progression, so `next()` yields `lo+k`
  at step `k` and the auto measure decreases by exactly one;
  `arbitrary()` is a single fixed unknown per type — the specialization
  shares ONE fresh `arb` symbol between the entry check and the exit
  assumption, so for empty ranges (`hi < lo`) the exit knowledge is
  precisely what the entry check proved.
- **What is dropped, and why that is sound:** only Verus's
  auto-generated wrapper bookkeeping (the `AutoDecreases` marker
  invariant, the wf/snapshot/init-tracking trio, the `AutoLoopEnsures`
  exit facts, the trigger-context assert — `true` by definition), whose
  entire content the synthesized integer facts re-derive. The
  exhausted-iterator arm's `assume has_resolved(x)` borrow expiries are
  relocated to the loop continuation, the same CFG point. Every
  user-written fact either survives verbatim (invariants and measures
  are unwrapped from the macro's `let i = peek(…)` binding) or aborts
  the translation: named-iterator loops (`for x in y: e`), invariants or
  bodies reaching the wrapper, user `break`/`continue` (stock Verus
  rejects them too, via the auto loop-ensures), user loop-`ensures`, and
  bodies assigning the loop variable or variables occurring in the
  bounds all fail closed.
- **Guards:** differential cases c117–c120 — a counting loop
  (invariant naming the loop variable), its off-by-one negative, and
  the two peek-semantics pins: `for i in 2..2 invariant i == 2`
  *passes* both verifiers (inclusive guard: `i` binds `lo` even when
  the body never runs) and a reversed range's invariant *fails* both
  (the loop variable is `arbitrary()`). The vec-reverse case study
  (double update through the loop, `final(v)` across the exit
  resolution) runs end to end.

## `while` loops holding a live `&mut` borrow

When a `while` loop holds a live `&mut` borrow, Verus's loop **condition
setup** is not a bare temp assignment but a branch that resolves the borrow
on the exit path: `tmp := if <cond> then true else { assume has_resolved(x);
tmp := false }`. Verus may precede this branch with pure temporary
assignments or deterministic calls (for example a slice `len` used by
`<cond>`). The lowering evaluates that prefix, uses `<cond>` as the loop
condition, and replays every false-arm resolution assumption in the loop
continuation (so `final(x)` sees the post-loop value) — the same relocation
the `for` lowering performs.

- **Assumption:** after a pure assignment/call prefix, the setup has exactly
  one `if` on the real condition; the true arm assigns the condition temp to
  `true`, and the false arm contains one or more `has_resolved` assumptions
  and exactly assigns it to `false`. Other effects or loose constant-like
  shapes fail closed.
- **Guards:** differential c125/c126 (`&mut` while-loop, with a
  wrong-length negative); c162/c163 (native slice length, projected mutation,
  and a wrong final assertion); `examples/m3-vec-set::zero_prefix` runs end to
  end.

Loop/for assignment collection also treats a projected place as an update to
its root object. `buf[i] = …` havocs `buf` using the root type recovered from
the function's variable table; it never binds `buf` at the element type.
Absent root type information is a fail-closed lowering error. This is a
front-end correspondence rule, not an additional Lean axiom or VCGen rule.

Slice parameters and values (`&[T]` / `&mut [T]`) emit the same physical
`usize` length range fact (`0 ≤ seqlen s < usizeMod`) as `Vec<T>` at every
value-introduction site, matching Verus's `vstd::slice` length invariant so
unbounded-length slice loops (`i < s.len() ==> i + 1 < usizeMod`) verify
without artificial caller bounds (guarded by c283/c284).

## Bitwise complement (`!x`)

Verus's `UnaryOp::BitNot` has two modes: `BitNot(None)` for signed/unbounded
integers (`-x - 1`) and `BitNot(Some(w))` for unsigned width-`w` integers
(complement modulo `2^w`). The adapter lowers `BitNot(None)` directly to
`(-1) - x` and `BitNot(Some(Width(w)))` (for `w ∈ {8, 16, 32, 64, 128}`, or
pinned `ArchWordSize`) to `(bitop xor u w x (2^w - 1))` using the existing
`Vermilion.Bits.bxor` (`BitVec w`) definition; unpinned `usize` (`Either32Or64`)
fails closed because `!0usize` depends on word width. All Lean-side bit-vector
identities (`shl_eq_mul`, `bor_shl_eq_add`, `bxor_allOnes_eq_sub`,
`band_bxor_allOnes_*`, `band_of_lt_pow_mul`) are kernel-checked theorems in
`Vermilion.Bits` with zero added axioms (guarded by c279–c282).

## `Vec::pop` / `Seq::subrange` (contiguous slices)

`v.pop()` uses vstd's contract: it returns `Option<T>` and, in the nonempty
branch, relates the shortened view to `old@.subrange(0, len-1)` and the
returned element to `old@[len-1]`. `Seq::subrange(s, i, j)` is modeled as the
`List` slice `(s.drop i).take (j-i)`, with `@[simp]` lemmas `len_subrange`
(length `j-i`) and `index_subrange` (slot `k` reads `s[i+k]`), both guarded
by the in-range side conditions `0 ≤ i ≤ j ≤ len` / `0 ≤ k < j-i` that Verus
also requires.

- **Assumptions:** the `List`-slice model agrees with Verus's `subrange`
  in range. Off range Verus leaves the result unspecified, and the model
  fixes it (a reversed range is `[]`): see "Concrete off-domain values"
  below. `Option`/`Some`/`None`
  are the ordinary lowered `core::option::Option` inductive; the returned
  element and the `None` branch carry no extra trust.
- **Automation note:** the side conditions are arithmetic, which simp's own
  discharger cannot prove (e.g. `4 ≤ len s` from `len s ≥ 5`); the `vrml`
  ladder gained a `simp (disch := omega)` rung so simple slice/pop
  obligations close without hand proofs. A failed tactic is still a `sorry`,
  never a false accept.
- **Guards:** differential cases c121–c124 (pop and subrange, each with a
  wrong-value negative). Case studies `vec-pop` and `vec-pop-uninterp` (the
  last `vectors.rs` function, blocked on both uninterpreted spec fns and
  pop) run end to end.

## Executable slice ranges

Rust expressions `&src[start..end]` and `&src[start..]` arrive from the pinned
Verus middle end through the generic `SliceIndex::index` contract. Mutable
forms arrive through `SliceIndex::index_mut` and Verus's returned-reference
prophecy encoding. For the two exact concrete index types
`core::ops::Range<usize>` and `core::ops::RangeFrom<usize>` over a slice,
Vermilion reconstructs ordinary call contracts over the same `Seq::subrange`
model:

- `Range` proves `start <= end && end <= src@.len()` and assumes
  `result@ = src@.subrange(start, end)`;
- `RangeFrom` proves `start <= src@.len()` and assumes
  `result@ = src@.subrange(start, src@.len())`.

The mutable contracts prove the same bounds, set the returned view's initial
value to the matching subrange of `old(src)`, and reconstruct `final(src)` as
the old prefix concatenated with `final(result)` and, for a bounded `Range`,
the old suffix. A following ordinary `copy_from_slice` call must prove equal
lengths and sets `final(result)` to the source view, so the owner writeback is
derived rather than assumed independently.

The explicit requirements are essential. Verus's delegated `call_ensures`
`FnDef` closure contains the result relation but, for this SST shape, not the
inherited `Index`/`IndexMut` trait precondition. Treating only that closure as
the whole contract would permit an out-of-bounds view. The adapter therefore
matches the exact core trait path, exact range type, slice receiver, and
resolved associated output, synthesizes both bounds and result relations, and
fails closed for every other delegated closure shape.

- **Assumptions:** this is a reviewed front-end/vstd correspondence boundary:
  the exact Verus slice-index specifications are represented by Vermilion's
  already documented `Seq::subrange`, sequence concatenation, and mutable
  prophecy models. The fork's contracts are part of the reviewed pin. No new
  Lean axiom, IR form, or VCGen rule is introduced.
- **Guards:** c164/c165 pin `Range` value semantics; c166/c167 pin
  `RangeFrom`; c168/c169 require both out-of-bounds forms to fail at the same
  Rust span as Verus. c173/c175 pin mutable bounded/suffix copying; c174 pins
  wrong owner writeback; c176 pins bounds; c177 pins unequal copy lengths.
  The fork also carries native positive and negative slice regressions.

## Checked assertions in `while` condition setup

Verus's SST can evaluate checked arithmetic before it computes a loop's
boolean condition, representing the safety check as `Assert` followed by the
matching `Assume`. Vermilion accepts only that immediately matched assumption
shape. The assertion is lowered as an ordinary obligation at the arbitrary
loop head, where only type facts and user invariants are available; the
condition is branched on only after those checks. Assertions reached through a
short-circuit arm are implication-guarded by the arm condition. A proved head
check may then be retained when the final condition is evaluated at exit.

- **Assumptions:** none beyond the already documented correspondence between
  Verus SST assertions/assumptions and Vermilion's existing `Assert`, `Branch`,
  and isolated `Loop` forms. An unmatched assumption, effectful setup, or
  unsupported statement fails closed. No Lean axiom or new VCGen rule is used.
- **Guards:** c170 proves checked arithmetic in a condition from an adequate
  invariant; c171 is rejected at the same bounds span as Verus when that fact
  is absent; c172 proves an unreachable short-circuit RHS does not impose its
  arithmetic check unconditionally.

## `Seq::add` (the spec `+` on sequences)

`s + t` on `Seq` (vstd `Seq::add`) is modeled as `List` append, with the
characterizing lemmas `len_add` (additive length) and the boundary split
`index_add_left` / `index_add_right` (`(s+t)[i]` reads `s[i]` below
`s.len()` and `t[i - s.len()]` from there on). All three are proved from
the model — nothing enters the trusted base.

- **Assumptions:** none beyond the `Seq`-as-`List` model itself; the
  boundary-split lemmas carry the same in-range side conditions Verus's
  axioms do, and off-range indexing stays unspecified.
- **Automation note:** the lemmas are tagged `@[simp, grind =]`. The grind
  tags matter: quantified per-element contract hypotheses (the `u64` range
  facts) make an uninformed `grind` — the ladder's first rung — e-match
  into a deep case split that burned the whole heartbeat budget and
  starved the simp rungs that would have closed the goal. Alongside the
  tags, every deterministic ladder rung now runs under its own bounded
  heartbeat budget, so a diverging rung registers as that rung's failure
  (fast, and with the tactic state rolled back) instead of timing the
  obligation out. A failed ladder is still a `sorry` twin to prove
  interactively, never a false accept.
- **Guards:** differential cases c127 (parity-pass) and c128 (wrong right
  element — both reject). `examples/m2-seqadd` runs end to end.

## S1: `Seq::to_multiset`, `Vec::clone`/`split_off`, functional views

Landed for the merge-sort case study (stage S1 of
docs/reports/target-projects.md); four distinct trust surfaces:

- **`Seq::to_multiset`** is a CLOSED vstd spec fn (sealed recursive body);
  we model it as `Multiset.ofList` over the `Seq`-as-`List` model. This is
  semantically the vstd definition (the multiset of elements), and every
  fact vstd exposes through `to_multiset_ensures` broadcast lemmas is a
  PROVED prelude/Mathlib lemma here (`toMultiset_add`, `toMultiset_push`,
  `toMultiset_len`) — nothing axiomatized.
- **`Vec` length bound**: a `Vec` binder's type facts now include
  `inUnsignedRange 64 (len v@)`, mirroring Verus's Vec type invariant
  (a vector's length physically fits usize). This is an ASSUMED fact with
  the same status as the per-element range facts; spec `Seq`s do not get
  it. It is what makes `i + 1` overflow checks against `i < v.len()`
  provable inside isolated loop iterations.
- **Functional-view substitution**: a call whose contract is requires-free
  with single ensures `result == e` (`Vec::len`) substitutes `e` for its
  destination instead of binding a contracted fresh symbol. Soundness:
  the substitution is exactly the contract's content (an equation), and
  the result's type-range facts are preserved as assumes; determinism is
  given by the equation's shape. Same folding powers pure while-condition
  setups (short-circuit `&&` over functional calls).
- **`<Vec<T> as Clone>::clone`, machine-int/bool `T`**: synthesized
  contract `result@ == vec@`. vstd's real spec says `cloned::<T>`
  pointwise plus an extensionality bridge; for these `T` vstd's own clone
  specs `returns` the value, so `cloned` collapses to equality and the
  synthesized contract is equivalent. Other element types take vstd's
  contract as written, with `cloned` lowered as a function-item predicate
  (below).
- **Guards:** c129/c130 (split_off subranges, wrong-subrange negative),
  c131/c132 (to_multiset congruence, push-changes-multiset negative);
  `case-studies/merge-sort` verified end to end (31 automatic + 9
  interactive twin proofs).

## The vstd mirror registry (V2)

vstd spec fns beyond the structural IR core lower as
`(vstdapply "vstd::…" args…)` and resolve by name against
`Vermilion.Vstd.Registry` (`specFnRegistry`). The registry has exactly
the trust status the hard-coded op table had — "this vstd function MEANS
this model definition" — moved from Rust code into reviewable Lean data,
one line per function next to the proved lemma surface that backs it.
Unregistered paths fail closed at generation time, naming the path.
`Vermilion/Vstd/Probes.lean` fails the build if a registry entry
references a nonexistent Lean name. The lemma half of the registry
(`lemmaRegistry`, for `broadcast use` hints — V4) is NOT trusted at all:
hints are droppable by construction and can only help automation close
an obligation that is stated in full either way.

Unsigned `rotate_left` is part of this reviewed mapping. The pinned Verus vstd
contract and `Vermilion.Vstd.Rotate` both reduce the shift modulo the unsigned
width, split out zero to avoid a full-width shift, and combine clipped-left
with logical-right bits. This is a conventional model-equivalence boundary,
not an axiom inside a proof: the generated goal uses the Lean definition and
the kernel checks all consequences.

Native u64 little-endian conversion is another reviewed mapping. Fork
ancestor `c329046d2…`, retained by current pin `32259d40b…`, attaches native
`to_le_bytes`/`from_le_bytes` to exact vstd byte
functions; `Vermilion.Vstd.Bytes` implements those functions arithmetically in
Lean. This is model equivalence at the registry boundary, not an assumed proof
fact. The fork's native positive/negative tests and differential c160/c161 pin
the direction and byte order.

`Seq::filter` is `#[verifier::opaque]` in vstd. Its model is `List.filter`
with the predicate decided classically, and the model definition is kept
out of the simp and grind sets: the ladder knows `filter` through the four
facts vstd's always-on `group_seq_lib_default` supplies (`lemma_filter_len`,
`lemma_filter_pred`, `lemma_filter_contains`,
`filter_distributes_over_add`), each a proved theorem of the model.
`broadcast use Seq::group_seq_extra` additionally supplies reverse
membership, push and push-length. Those theorems have no global simp or
grind attribute. The empty and `drop_last`/`last` equations prove this
model has vstd's defining recursion; `reveal(Seq::filter)` does not add
that recursion to proof search.

- **Guards:** c133/c134 (`Multiset::add` through the registry:
  congruence positive, add-is-not-identity negative); c158/c159 (exact `u64`
  rotations including zero/width/oversized counts and a wrong-result
  negative); c160/c161 (native u64 endian round trip and wrong byte order),
  plus the Verus fork's per-width rotation and native byte tests;
  c260–c262 (`Seq::filter`: the four default facts, a false length claim,
  and a true claim that needs the hidden definition — the last two must
  fail on both sides). c273/c274 exercise scoped push facts, both
  membership directions and the rejection of blanket length equality.

## `broadcast use` hints (V4)

`broadcast use G` of a broadcast GROUP (e.g. `group_seq_properties`)
lowers to `(broadcast "vstd::…")`; the generator resolves the path
through `Vermilion.Vstd.lemmaHints` and adds the resulting proved
mirror-lemma names to that obligation's `vrml` simp set. This is NOT a
trust surface: hints can only help the ladder close a goal that is
stated in full either way, never change the proposition; an unregistered
path contributes nothing (fail-open). The mirror lemmas themselves are
ordinary proved Lean theorems. Single-lemma `broadcast use` never reaches
this path — it is lowered to an `assume` of the lemma's quantified fact,
whose soundness is the same as any assumed callee `ensures` (the lemma is
proved, by Verus and, when in-crate, by us). **Guards:** c137 (a group
closes a concat-length goal), c138 (a group cannot prove a false
identity — hints are not axioms).

## Definitions, contracts, and injected facts

- **Recursive spec fns are range-guarded for totality**: a `nat`/machine
  parameter's range is a typing fact the `Int` embedding does not carry
  into a definition, so recursive bodies guard on their decreases
  measures being nonnegative and return `default` off-range — a valid
  interpretation of Verus's *unconstrained* off-range semantics. Unlike a
  wrong-variant read, a negative argument cannot reach such a function
  from a well-typed program, so the fixed value is not observable.
- **`usize`/`isize` follow the crate's word size (issue #26)**: a crate
  that pins it (`global size_of usize == 8;`) gets that width exactly.
  Otherwise Verus verifies for a 32-bit AND a 64-bit word, and so does
  Vermilion: ranges, clips and `usize::MAX`-style bounds use
  `Vermilion.usizeMod`, an `opaque` value of the subtype
  `{m // m = 2^32 ∨ m = 2^64}` (no axiom), and the ladder's
  normalization splits every obligation that mentions it into the two
  cases. Before this, the 64-bit bounds were used as obligations too:
  sound as hypotheses but too weak as overflow checks, they accepted
  `x + 1` at `x == 2^32 - 1` and other 32-bit overflows Verus rejects.
  At a symbolic width only `&`, `|`, `^` and `>>` on `usize` are lowered;
  `<<`, `!` and `isize` bit operations fail closed.
- **`broadcast use` facts are theorems, not axioms**: the lemma's own
  body is verified — by Verus and by us — before its quantified fact is
  assumed at any use point.
- **Generic trait bounds are dictionary-sound**: trait spec fns at an
  abstract `Self` are universally quantified function symbols, so the
  generic obligation is proved for *every* interpretation — in
  particular every impl. Exec-closure contracts use the same shape
  (`ClosureReq`/`ClosureEns` as fresh symbols constrained only by the
  assumed contract fact, exactly the SMT encoding's discipline).
- **Associated outputs are normalized only by a unique monomorphic impl
  equation** retained by the Verus middle end. No equation is assumed in Lean:
  the concrete type replaces the SST projection before IR emission. Abstract,
  generic, or ambiguous projections are rejected at lowering. Differential
  c152/c153 pin the concrete positive/negative semantics, and the generic
  refusal test pins the fail-closed side.

## Vacuity checks

Verdict parity cannot see an obligation whose hypotheses are contradictory:
it verifies whatever its goal says. Two checks look for that (issue #16).
`scripts/differential_vacuity.py` inserts `assert(false)` into expect-pass
corpus cases and fails if Lean proves a mutant Verus rejects.
`vrml_check --vacuity` (the `#vrml_vacuity` command) reports every
obligation whose hypotheses alone prove `False`; `scripts/test_vacuity.sh`
holds the corpus to an allowlist of inspected dead code. Neither is part of
the trusted base: they are bug detectors, and a vacuous obligation they miss
is still accepted. The probe tactics are bounded, so "not reported" means
"no cheap contradiction found", not "satisfiable".

## Compute proof blocks

`by (compute)`/`by (compute_only)` goals are evaluated by Verus's
interpreter *inside the `ast_to_sst` rerun our middle performs*: a true
computation arrives pre-discharged (its equation assumed downstream), a
false one aborts translation with an explicit error — fail-closed,
verified empirically. The interpreter is part of the shared Verus
middle (TCB component 1); no new trust beyond what VC placement already
assumes.

## Bit-vector proof blocks

`by (bit_vector)` (with optional `requires`) discharges as an
**isolated query**, exactly Verus's spun-off BV query: the obligation
sees only the block's `requires` plus the accumulated *type facts*
(invariants, never assumed conclusions) — isolation matters, because
the outer block Verus emits ASSUMES the conclusions for downstream use,
and a context-sharing lowering proved a false identity from its own
circular assumption. **The differential harness caught that** (a false
identity passed here while Verus failed) before it could land — the
mitigation the corpus exists to provide. The isolation reuses the
`(LOOP)` rule's scoping; goals close through the `Vermilion.Bits`
lemma set (BitVec-backed, kernel-proved, nothing trusted).

## Nonlinear assertion queries

`assert … by (nonlinear_arith)` reaches SST as
`AssertQuery { mode: NonLinear }`. It uses the same isolated discharge as a
bit-vector query: accumulated type/range invariants and the query's explicit
`requires`/body are visible, but the enclosing H is not. This distinction is
essential because the outer SST stream assumes the asserted conclusion for
the continuation before the spun-off query; importing that context would be
circular. Query-local binders, facts, and reveals are discarded after the
check. c141 is the positive guard, while c142 rejects `x*x == x` and would
pass under the circular lowering. Unsupported query modes remain fail-closed.

## Equality

- Verus's extensional equality (`=~=`, and spec `==` where it desugars
  to `ext_equal`) lowers to plain Lean `=` **only** where the model is
  genuinely extensional — checked recursively through datatype fields.
  `Map` anywhere in the compared type, spec-fn values, type parameters,
  and deep `=~~=` fail closed: our `Map`'s structural equality is finer
  than Verus's domain-wise one, which in assume position would claim
  more than Verus grants.
- Plain `==` at `Map` or `spec_fn` type stays structural and is
  *internally consistent*: a callee's ensures is proved structurally on
  our side before a caller assumes it structurally. The boundary
  condition is **trusted contracts** (vstd `assume_specification`)
  mentioning Map equality — none are in the fragment today; the Map
  model must be quotiented or normalized before one is admitted.
- `spec_vec_len(v)` is identified with `v@.len()` — exactly the
  equation of vstd's `group_vec_axioms`, which is in the default
  broadcast group, so the identification is what Verus itself assumes.

## Trait dispatch

Statically-resolved trait calls take their contract from the **trait
method's declaration** (instantiated at the call's type arguments) when
the impl declares none; an impl that redeclares materializes the
inherited clauses into its own declaration, which is then used.
Inherited `requires` is proved at every call site; impl bodies are
checked against the inherited `ensures`.

A trait may also PROVIDE a method body (`PartialOrd::gt`, `Ord::max`), and
vstd specifies that body's own facts as `default_ensures`, which Verus
keeps apart from the ordinary ensures. They are assumed at a call exactly
when the call runs the provided body — the SST call's `is_trait_default`,
which is what selects them in Verus's own encoding of the trait method's
ensures predicate. An overriding implementation, and a call through an
abstract `Self`, get the ordinary ensures alone.

A trait spec function applied at a concrete `Self` resolves to the
implementation whose header matches, including one generic in its own
parameters (`impl<T: PartialOrd> PartialOrdSpecImpl for Option<T>` at
`Option<u64>`): first-order matching of the implementation's trait
arguments against the call's, accepted only when exactly one
implementation matches and every parameter is determined.

- **Guards:** c83 (caller violating an inherited requires must fail both
  sides — this obligation was *missing* before 2026-07-13) and c84 (an
  impl violating the trait ensures must fail both sides). c248/c249
  (`max`/`min` through the provided body, and a false claim about `max`),
  c250/c251 (comparison operators on `Option<u64>`, and a false claim).
  c263/c264 distinguish an unspecified derived order from an explicit
  field-order specification. c265 rejects `>` claimed equivalent to `>=`;
  c278 rejects a default-body guarantee for an overridden `max` that can
  return neither input.

## Function-item contract predicates

`call_ensures(f, (a, …), r)` with `f` a named function — vstd's
`cloned(a, b)` is `call_ensures(T::clone, (&a,), b) || a == b`, and the
`default_ensures` of `PartialOrd::gt` speak of `Self::partial_cmp` this
way — is uninterpreted in Verus, with one axiom per item and in one
direction: `call_ensures(f, args, ret) ==> <ensures of f>` (for a trait
method, the declaration's ensures and those of the implementation the
type arguments select).

- **Encoding.** An occurrence lowers to `symbol(a, …, r) ∧ ensures[a, …,
  r]`. Under the axiom the predicate is equivalent to that conjunction, so
  the rewrite is valid in every position, hypothesis or goal. The symbol
  is a fresh predicate among the enclosing function's universal binders,
  one per (item, Rust type arguments): the obligation holds for every
  interpretation, Verus's included. Where the item's contract does not
  lower the conjunct is left out, which only knows less.
- **The key is the Rust type, not its Lean model.** `u8::clone` and
  `u16::clone` relate `Int`s both; `Rc<T>::clone` and `T::clone` relate
  the same model type and may promise different things. Sharing a symbol
  between two such items would let one item's ensures be concluded from
  the other's predicate.
- **`cloned`/`strictly_cloned`** are lowered as their bodies at the type
  the application names: a spec function generic in `T` is one Lean
  definition, which cannot say "the clone of whichever type `T` is".
  `hide`/`reveal` of either is refused, as is the predicate inside any
  other spec function body.
- **Not modeled:** `call_requires` on a function item (fails closed); the
  fact Verus assumes after a call, that the call's own result satisfies
  `call_ensures` of the callee. A postcondition that states `cloned(x,
  r)` about `r = x.clone()` for an abstract `T` is therefore not provable
  here; Verus proves it.
- **Guards:** c257 (derived `Clone` over `Vec`, `Option` and nested
  derives lowers and verifies), c258 (a claim about a derived clone's
  result, which has no specification, fails on both sides), c259 (a false
  ensures on a hand-written `clone` built from field clones fails on both
  sides), and the default-ensures cases above. c270/c271 cover nested
  derived and `Vec` fields; c272/c275 check both sides of the `Copy`
  derive's equality contract.

## Spec function instances

A spec function is emitted once, generic in its type parameters. One
whose body dispatches on a type parameter — the `Option<T>` comparison
spec calls `T`'s — has no such definition: Verus passes the type along, a
Lean definition generic in `T` cannot. It is emitted once per concrete
instantiation instead, as `<name>_at_<types>`, with the inner
applications resolved statically. The application stays an application
of a named definition; nothing is inlined. Two instantiations whose
rendered names coincide are refused rather than merged, and an
application at a type that is still abstract fails closed.
**Guards:** c250/c251.

## Kernel-checked automation & library additions (untrusted proof search)

Proof-search tactics and library lemmas in `Vermilion.Obligations`,
`Vermilion.Vstd.Seq`, and `Vermilion.Vstd.SeqLib` are **not** part of the
TCB: every proof term they synthesize is checked by Lean's kernel and
audited by `#vrml_audit` against `["propext", "Classical.choice", "Quot.sound"]`.
- `Vermilion.Vstd.Seq` / `Vermilion.Vstd.SeqLib` carry kernel-checked
  `@[simp, grind =]` prefix-subrange and `dropLast`/`last`/`push`/`update`
  identities (`dropLast_push`, `last_push`, `dropLast_update_last`,
  `last_update_last`, `subrange_zero_update_of_ge`, `dropLast_subrange_succ`,
  `last_subrange_succ`).
- `Vermilion.Obligations` adds deterministic, kernel-checked ladder rungs and
  fast paths: `vrml_split_ifs_fast` / `vrml_split_ifs_hyps_fast` with O(unique)
  in-range `emod` collapse (`collapseInRangeEmods`, including symbolic
  `Vermilion.usizeMod` bounds and positive-divisor `ediv` propagation via
  kernel-checked `vrml_emod_eq_of_lt`, `ediv_nonneg_of_nonneg_pos`, and
  `ediv_lt_of_lt_pos`), `vrml_fast_omega` (sound hypothesis weakening that
  clears `∀`, non-negation `P → Q`, `Iff`/`Exists`, and unrelated bitwise/index
  disjunctions before `omega`), algebraic `ite`/`dite` accessor collapse
  (`reduceIteAccessors` via `pred_ite_false_true`/`pred_ite_true_false` and
  `if_pos`/`if_neg`/`dif_pos`/`dif_neg`), `datatype_cases` for
  2-constructor `Result`/`Option` branch-join chains, `quant_saturate` for
  symbolic 1-var/2-var/curried `Int`/`Seq` quantifier instantiation, loop-step
  induction (`v < bound + 1`), pairwise boundary/trichotomy splits, pure MetaM
  existential witness search (`Exists.intro` + `Iff` splitting under binders),
  `Vermilion.chooseSpec` modus ponens (with O(n) α-equivalence matching),
  1-constructor struct projection unification (`dsimp` across goal and
  hypotheses), hypothesis-side recursive unfolding (`vrml_unfold_rec_hyps` +
  dead-branch `exfalso; vrml_fast_omega`), direct-`MetaM` `Omega.omega`
  (`fastOmegaCloseGoal` with O(1) reflexivity/literal/unbounded-binder fast
  paths and `.reducible` `chooseSpec` generalization), targeted memoized
  2-pass `Seq`-simplification (`qsSimpSeq`, collapsing `Seq.len_*` before
  `Seq.index_*`), non-FVar `chooseSpec` index equality rewriting
  (`qsRewriteChooseSpecEqs`), 2-level complementary `if/else` fork witness
  search for `∃` goals (`qsTryExistsForkFastPath`), kernel-checked
  `congrArg` index equality (`tryCongrIndexEq`), `vrml_emod_mod_of_le`
  nested-modulo collapse, `Seq.subrange_zero_of_eq_len` / cycle-free `Seq`
  equality rewriting, ordered `bor_shl_eq_add` reduction before `shl_eq_mul` in
  `vrml_scalar_saturate`, capping `split_ifs_hyps`/`datatype_cases` inside
  `vrml_ladder`, and scoping the issue-#51 `vrmlHypCap` guard strictly to
  `nlinarith`/`clip_nlinarith` so >80-hypothesis linear validators still
  traverse the deterministic rungs safely. In `vermilion_direct`, return-position
  datatype `Expr::Ite` trees (`Result`/`Option`/enums) lower via a fresh join
  binder and `Statement::Branch` rather than embedding `iteP` over `Prop`
  guards inside `ensures` (eliminating spurious `evidence_decidable_prop`
  obligations, issue #48, without changing interactive `Evidence.lean` for
  explicit `if b` conditionals over `Prop` expressions). In addition,
  `Vermilion.Prelude` provides computable, 0-axiom
  `Decidable (inUnsignedRange bits x)` and `Decidable (inSignedRange bits x)`
  instances for fixed-width parameter guards inside recursive `spec fn`s, and
  `Vermilion.Ir.Print.Expr.needsClassical` recurses into `lhs` of
  constant-divisor `ediv`/`emod` so nested `ediv` const-expressions are
  properly emitted as `noncomputable`.
- **Guards:** c285/c286 (little-endian `bor`/`shl` byte reconstruction),
  c287/c288 (`Seq` `drop_last`/`last`/`push`/`update`/`subrange`),
  c289/c290 (chained `Result` match joins), c291/c292 (quantified
  sorted `Seq` monotonicity), c293/c294 (`checked_add` `Option`/`ite` loop
  with pairwise non-overlapping invariant), c295/c296 (binary search over
  strictly sorted `Seq` with `usize` midpoint `ediv`/`emod` + trichotomy),
  c297/c298 (`Iff` + `choose` witness equivalence over `Seq.subrange`),
  c299/c300 (recursive `dite` `spec fn` over 1-constructor struct `Seq`),
  c301/c302 (return-position datatype `if/else` without `Evidence.lean`),
  c303/c304 (hypothesis-side recursive spec unfolding via `vrml_unfold_rec_hyps`),
  c305/c306 (multi-`choose` + complementary `if/else` fork `point_in_any` `Iff`),
  c307/c308 (adjacent `j < pw + 2` step preservation + `vrml_emod_mod_of_le`),
  and c309/c310 (`Decidable (inUnsignedRange)` in recursive `spec fn` +
  `needsClassical` nested `ediv` inside `emod`),
  each paired with a fail-closed negative control.

## What keeps this honest

- The **differential corpus** (`tests/differential/`) runs every case
  through both verifiers and requires verdict *and* failure-span
  agreement (176/176 and 86/86 at the current checkpoint). Every soundness
  assumption above that can be exercised has a negative case that must
  fail on both sides.
- Deliberate divergences are documented in [docs/ir.md](ir.md)
  (trigger-starvation failures we don't reproduce; nonlinear truths
  Verus's default prover rejects but our `nlinarith` rung proves;
  Map-bearing `=~=` we reject while Verus proves it).
- The endgame is to *discharge* these assumptions: a formal semantics
  for the IR and a verified weakest-precondition generator
  ([docs/vcgen.md](vcgen.md) is the policy it must reproduce; see
  `.claude/memory/foundational-vcgen.md` and the plan's roadmap).

## Front-end accommodations (fork)

The pinned Verus is our fork (`ilyasergey/verus`, branch `dev`): upstream plus
the opt-in VIR export hook (`VERUS_VIR_EXPORT`, formerly a local patch),
statically checked `debug_assert!`, tuple-pattern function parameters and
contract bindings, custom tuple-keyed `IndexMut`, and tuple-destructuring
assignment. It also carries exact native endian/rotation contracts and the
missing `RangeFrom<usize>` slice-index specification. Nothing is assumed by
these accommodations. `debug_assert!`
becomes a proof obligation and is erased at runtime; tuple parameters become
synthetic formals plus entry destructuring; `IndexMut` uses the static vstd
contract; tuple assignment consumes rustc's evaluate-RHS-once synthetic
declaration followed by ordinary component assignments. Native positive,
negative, bounds, compile, and erasure tests pin these transformations, and vstd
re-verifies unchanged (1,972/0) in debug and release. Conditions whose spec
reading is ill-typed and component assignments outside the supported place
fragment still fail closed at the front end.
