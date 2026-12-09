import Vermilion.Vstd.Seq
import Vermilion.Vstd.SeqLib
import Vermilion.Vstd.Set
import Vermilion.Vstd.Map
import Vermilion.Vstd.Multiset
import Vermilion.Vstd.Wrapping

/-! # Vermilion prelude

Non-vstd semantic primitives of the shallow Verus embedding: Euclidean
integer division/remainder, the pure spec-level conditional `iteP`, the
machine bit-operation library (`Bits`, M4), and the machine-int range
predicates. The vstd collection models (`Vermilion.Seq`/`Set`/`Map`/
`Multiset`) now live under `Vermilion/Vstd/`, mirroring the vstd module
tree; they are re-exported here (via the imports above) so
`import Vermilion.Prelude` still brings the whole model surface. -/

namespace Vermilion

/-! Named semantic choices for the shallow Verus embedding. -/

/-- An opaque value used to preserve Verus's underspecified division by zero. -/
opaque divZero : Int → Int

/-- Euclidean integer division, deliberately opaque when the divisor is zero. -/
noncomputable def ediv (x y : Int) : Int :=
  if y = 0 then divZero x else x / y

/-- An opaque value used to preserve Verus's underspecified remainder by
zero. Separate from `divZero`: SMT-LIB constrains neither `div` nor `mod`
at a zero divisor, so `x % 0 = x` must not be provable here either
(issue #4). -/
opaque modZero : Int → Int

/-- Euclidean integer remainder, deliberately opaque when the divisor is
zero; coupled to `ediv` (`x = y * ediv x y + emod x y`) away from zero. -/
noncomputable def emod (x y : Int) : Int :=
  if y = 0 then modZero x else x % y

@[simp] theorem ediv_of_ne_zero (x : Int) {y : Int} (h : y ≠ 0) :
    ediv x y = x / y := by
  simp [ediv, h]

@[simp] theorem emod_of_ne_zero (x : Int) {y : Int} (h : y ≠ 0) :
    emod x y = x % y := by
  simp [emod, h]

/-! ## The architecture word size (issue #26)

Verus verifies a crate that does not pin `size_of usize` for an
architecture word of 32 OR 64 bits (`ArchWordBits::Either32Or64`): a
`usize` lies in `[0, 2^w)` for a symbolic `w`, so an overflow check must
hold at both widths and nothing may depend on which one it is. `usizeMod`
is that `2^w`: an `opaque` value of a subtype that carries the two
possibilities, so its value is unknowable but the disjunction is a theorem
(no axiom is added). -/

/-- `2^32` or `2^64`, and nothing more is known. -/
def UsizeModulus : Type := {m : Int // m = 2 ^ 32 ∨ m = 2 ^ 64}

instance : Inhabited UsizeModulus := ⟨⟨2 ^ 64, Or.inr rfl⟩⟩

/-- The symbolic architecture word modulus. -/
opaque usizeModulus : UsizeModulus

/-- `2^w` for the symbolic architecture word size `w ∈ {32, 64}`. -/
def usizeMod : Int := usizeModulus.val

theorem usizeMod_cases : usizeMod = 2 ^ 32 ∨ usizeMod = 2 ^ 64 :=
  usizeModulus.property

/-- The form `omega` consumes (it does not evaluate `^`). -/
theorem usizeMod_cases' :
    usizeMod = 4294967296 ∨ usizeMod = 18446744073709551616 := by
  have h := usizeMod_cases
  norm_num at h
  exact h

@[simp] theorem usizeMod_ne_zero : usizeMod ≠ 0 := by
  rcases usizeMod_cases' with h | h <;> rw [h] <;> decide

theorem usizeMod_pos : 0 < usizeMod := by
  rcases usizeMod_cases' with h | h <;> rw [h] <;> decide

/-- An in-range unsigned `usize` clip is the identity: the rewrite an
interactive proof uses where it would use `Int.emod_eq_of_lt` against a
literal modulus. -/
theorem emod_usizeMod_of_lt {x : Int} (h0 : 0 ≤ x) (h1 : x < usizeMod) :
    emod x usizeMod = x := by
  rw [emod_of_ne_zero x usizeMod_ne_zero]
  exact Int.emod_eq_of_lt h0 h1

/-- After `usizeMod` is replaced by one of its two values, an unpinned
`usize` clip `Vermilion.emod x usizeMod` becomes a remainder by a literal,
which `omega` reads. -/
theorem emod_usize32 (x : Int) : emod x 4294967296 = x % 4294967296 :=
  emod_of_ne_zero x (by decide)

theorem emod_usize64 (x : Int) :
    emod x 18446744073709551616 = x % 18446744073709551616 :=
  emod_of_ne_zero x (by decide)

/-- A value Verus leaves unspecified, such as a datatype field read through
the wrong variant (`None.unwrap()`, `get_Rect_width (Circle r)`). `opaque`,
like `divZero`: nothing can be proved about it except that it equals
itself. The `tag` (the accessor's name) keeps distinct unspecified reads
distinct. Before, these reads returned `default`, so automation proved
`None::<int>.unwrap() == 0`, which Verus cannot. -/
opaque unspecified {α : Type u} [Inhabited α] (tag : String) : α

/-! Machine-width remainder chains. Verus lowers every u64 (etc.)
operation through an exact clip, so spec/impl comparisons pile up
`((e % 2⁶⁴) % k) % 2⁶⁴`-style chains against a plain `e % k`. The three
collapse lemmas below let the existing rungs normalize such chains
(aeneas/sha3 `theta_d.ensures_7`, `impl__9.index_mut.ensures_3_1`,
`impl__10.xor_byte_at.ensures_7` after the 4.33 toolchain move): the
`grind` rung uses the two range-conditioned lemmas as rewrites with
cutsat discharging the side conditions from the `inUnsignedRange`
hypotheses Verus emits alongside each clip, and the omega-discharged
simp rung fires `emod_eq_self_of_ediv_eq_zero` where the bounds are in
context.

Tagging discipline: neither range-conditioned lemma may be `@[simp]`.
Their range side conditions are exactly what `simp_all` proves from the
conjunction-split `inUnsignedRange` hypotheses (or decides outright for
literals), so as simp lemmas they finish mod-collapses inside
interactive twin proofs and close goals whose scripted continuations
expect them open (sha3 `rho.invariant_preserve_0_3` and
`theta_inner.invariant_preserve_0_2` script `have`s after a `simp_all`),
and user twins are never edited to chase library growth. The simp side
of the collapse is `emod_eq_self_of_ediv_eq_zero` below, whose
division-form guard plain simp cannot discharge but the ladder's omega
discharger can. -/

/-- Collapse the outer remainder of `(a % b) % c` when `0 < b ≤ c`: the
inner remainder already lies in `[0, b) ⊆ [0, c)`. In the machine-width
chains both `b` and `c` are literals. -/
@[grind =] theorem emod_emod_of_le (a b c : Int) (hb : 0 < b) (hbc : b ≤ c) :
    a % b % c = a % b :=
  Int.emod_eq_of_lt (Int.emod_nonneg a (by omega))
    (lt_of_lt_of_le (Int.emod_lt_of_pos a hb) hbc)

/-- A remainder that provably does not wrap is the identity (conditional
form of `Int.emod_eq_of_lt`). -/
@[grind =] theorem emod_eq_self_of_range (a b : Int) (h1 : 0 ≤ a) (h2 : a < b) :
    a % b = a := Int.emod_eq_of_lt h1 h2

/-- The same identity with the range packaged as `a / b = 0` (for `b > 0`
this is exactly `0 ≤ a < b`). This is the `@[simp]` carrier of the
collapse: the guard is provable by the `omega` discharger of the ladder's
`simp_disch_omega` rung wherever the `inUnsignedRange` facts are in
context, while plain `simp`/`simp_all`, whose discharger happily proves
the *inequality* forms from split hypotheses, has no route from `a < b`
to a division fact, so twin-proof `simp_all` behavior is unchanged.
No positivity hypothesis is needed: for `b = 0` the guard holds
(`a / 0 = 0`) but so does the conclusion (`a % 0 = a`), and in general
`a % b = a - b * (a / b) = a`. -/
@[simp] theorem emod_eq_self_of_ediv_eq_zero (a b : Int) (h : a / b = 0) :
    a % b = a := by
  rw [Int.emod_def, h, Int.mul_zero, Int.sub_zero]

/-- Pure conditional for a Verus spec-level `if`. Verus requires the
condition of an `if` to be `bool`, so the lowered condition is a
proposition; taking the `Decidable` instance keeps the common case — a
comparison or boolean connective — and every spec function built on it
**computable**, so those generated definitions need no `noncomputable`.
A condition instance synthesis cannot see through (an opaque Prop-valued
spec-fn application like dalek-lite's `is_negative a`, a quantifier, a
Rust-`bool` parameter) gets the classical fallback explicitly: the
theorem layer emits module-wide `Decidable` evidence (docs/vcgen.md,
`(EVIDENCE-DECIDABLE-PROP)`), and an affected spec-fn *definition* —
which precedes that evidence — is rendered under `open Classical in`
and marked `noncomputable`. Nothing goes classical silently. -/
def iteP {α : Sort u} (c : Prop) [Decidable c] (a b : α) : α :=
  if c then a else b

@[simp] theorem iteP_pos {α : Sort u} {c : Prop} [Decidable c] (h : c) (a b : α) :
    iteP c a b = a := by
  simp [iteP, h]

@[simp] theorem iteP_neg {α : Sort u} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    iteP c a b = b := by
  simp [iteP, h]

/-- Verus `nat` clipping: saturation at zero. A DEDICATED prelude function
so the lowered operand occurs exactly once — emitting the conditional
`iteP (e ≥ 0) e 0` inline restates `e`, and nested nat arithmetic then
grows exponentially in the clip depth (dalek-lite DL8, `from_bytes`).
Computable (the guard's `Decidable` instance synthesizes). -/
def natClip (x : Int) : Int := iteP (x ≥ 0) x 0

/-- The defining equation, `@[simp]` (and `@[grind =]`) so provers
immediately see the same conditional shape the inline expansion used to
produce. -/
@[simp, grind =] theorem natClip_eq (x : Int) :
    natClip x = iteP (x ≥ 0) x 0 := rfl

/-- Collapse a `nat` clip whose operand is provably nonnegative — the
workhorse for interactive proofs over the `Int`-modeled `nat` layer. -/
theorem natClip_of_nonneg {x : Int} (h : 0 ≤ x) : natClip x = x := by
  simp [natClip, iteP, h]

/-- Verus signed clipping at width `bits ≥ 1`: the Euclidean residue
modulo `2^bits`, interpreted in the two's-complement interval. Dedicated
single-occurrence form for the same reason as `natClip`. -/
def sclip (bits : Nat) (x : Int) : Int :=
  iteP (x % 2 ^ bits ≥ 2 ^ (bits - 1)) (x % 2 ^ bits - 2 ^ bits) (x % 2 ^ bits)

/-- The defining equation, `@[simp]`/`@[grind =]` for the same reason as
`natClip_eq`. -/
@[simp, grind =] theorem sclip_eq (bits : Nat) (x : Int) :
    sclip bits x =
      iteP (x % 2 ^ bits ≥ 2 ^ (bits - 1)) (x % 2 ^ bits - 2 ^ bits)
        (x % 2 ^ bits) := rfl

open Classical in
/-- Verus `choose|x| P(x)` (docs/vcgen.md): some value satisfying `p` when
one exists — Hilbert choice over the Verus-checked guard — otherwise a
fixed unconstrained value of the type, mirroring Verus's `as_type`
coercion of an unsatisfiable choose. Ordinary definition, kernel-checked;
the characterizing fact below is a theorem, so obligations assuming its
ground instances add nothing to the trusted base. -/
noncomputable def chooseSpec {α : Type u} [Inhabited α] (p : α → Prop) : α :=
  if h : ∃ x, p x then Classical.choose h else default

/-- The conditional characterizing fact: exactly Verus's choose axiom
(`(exists x. inv ∧ cond) ==> inv ∧ cond` at the skolem), injected as a
per-occurrence ground hypothesis by the generator. -/
theorem chooseSpec_spec {α : Type u} [Inhabited α] {p : α → Prop}
    (h : ∃ x, p x) : p (chooseSpec p) := by
  unfold chooseSpec
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Interactive escape hatch: a guard that holds of every satisfying value
AND of `default` holds of the chosen value unconditionally (the shape of
Verus's unconditional `has_type`; scalar range guards all contain 0). -/
theorem chooseSpec_guard {α : Type u} [Inhabited α] {p G : α → Prop}
    (himp : ∀ x, p x → G x) (hdef : G default) : G (chooseSpec p) := by
  unfold chooseSpec
  split
  · exact himp _ (Classical.choose_spec ‹_›)
  · exact hdef

/-! ## Machine bit operations (M4, Lean-native)

Modeled through `BitVec` with proved conversions — ordinary definitions
the kernel checks, nothing trusted, no SMT-facing encodings
(`.claude/memory/m4-lean-native-libraries.md`). Unsigned results read
back through `toNat` (always in `[0, 2^w)`), signed through `toInt`. -/
namespace Bits

/-- Unsigned bitwise AND at width `w`. -/
def band (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) &&& (BitVec.ofInt w y)).toNat

/-- Unsigned bitwise OR at width `w`. -/
def bor (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) ||| (BitVec.ofInt w y)).toNat

/-- Unsigned bitwise XOR at width `w`. -/
def bxor (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) ^^^ (BitVec.ofInt w y)).toNat

/-- Unsigned left shift at width `w` (truncating). -/
def shl (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) <<< y.toNat).toNat

/-- Unsigned (logical) right shift at width `w`. -/
def shr (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) >>> y.toNat).toNat

/-- Signed variants read back through `toInt`. -/
def sband (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) &&& (BitVec.ofInt w y)).toInt
def sbor (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) ||| (BitVec.ofInt w y)).toInt
def sbxor (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) ^^^ (BitVec.ofInt w y)).toInt
def sshl (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x) <<< y.toNat).toInt
def sshr (w : Nat) (x y : Int) : Int :=
  ((BitVec.ofInt w x).sshiftRight y.toNat).toInt

/-- Unsigned results are nonnegative. -/
@[simp, grind] theorem band_nonneg (w : Nat) (x y : Int) :
    0 ≤ band w x y := Int.natCast_nonneg _
@[simp, grind] theorem bor_nonneg (w : Nat) (x y : Int) :
    0 ≤ bor w x y := Int.natCast_nonneg _
@[simp, grind] theorem bxor_nonneg (w : Nat) (x y : Int) :
    0 ≤ bxor w x y := Int.natCast_nonneg _

/-- Unsigned results are below `2^w`. -/
@[simp, grind] theorem band_lt (w : Nat) (x y : Int) :
    band w x y < (2 : Int) ^ w := by
  have h := BitVec.isLt ((BitVec.ofInt w x) &&& (BitVec.ofInt w y))
  simp only [band]
  exact_mod_cast h
@[simp, grind] theorem bor_lt (w : Nat) (x y : Int) :
    bor w x y < (2 : Int) ^ w := by
  have h := BitVec.isLt ((BitVec.ofInt w x) ||| (BitVec.ofInt w y))
  simp only [bor]
  exact_mod_cast h
@[simp, grind] theorem bxor_lt (w : Nat) (x y : Int) :
    bxor w x y < (2 : Int) ^ w := by
  have h := BitVec.isLt ((BitVec.ofInt w x) ^^^ (BitVec.ofInt w y))
  simp only [bxor]
  exact_mod_cast h

/-- The in-range read-back: `toNat ∘ ofInt` is the identity on
`[0, 2^w)` — the conversion lemma every identity below leans on. -/
theorem toNat_ofInt_of_range (w : Nat) (x : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w) :
    (((BitVec.ofInt w x)).toNat : Int) = x := by
  simp [BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt low high]
  omega

/-- Logical shifts stay in the unsigned range (mirrors `band_lt` — gives
the arithmetic rungs an atom bound for every `shl`/`shr` application). -/
@[simp, grind] theorem shl_nonneg (w : Nat) (x y : Int) :
    0 ≤ shl w x y := Int.natCast_nonneg _
@[simp, grind] theorem shl_lt (w : Nat) (x y : Int) :
    shl w x y < (2 : Int) ^ w := by
  have h := BitVec.isLt ((BitVec.ofInt w x) <<< y.toNat)
  simp only [shl]
  exact_mod_cast h
@[simp, grind] theorem shr_nonneg (w : Nat) (x y : Int) :
    0 ≤ shr w x y := Int.natCast_nonneg _
@[simp, grind] theorem shr_lt (w : Nat) (x y : Int) :
    shr w x y < (2 : Int) ^ w := by
  have h := BitVec.isLt ((BitVec.ofInt w x) >>> y.toNat)
  simp only [shr]
  exact_mod_cast h

/-! ### Bit↔arithmetic bridge (issue #35, dalek-lite DL4)

Characterization lemmas that let the arithmetic rungs (`omega`,
`scalar_saturate`) consume bit operations on in-range operands: a logical
right shift is division by a power of two, masking with `2^k - 1` is
reduction mod `2^k`. Deliberately *conditional* on the operand range — the
saturation rung applies them with an `omega` discharger, so they fire
exactly where the context proves the operand in range (contract foralls
over byte arrays, machine-int type facts), including operands that are
`Seq.index` applications rather than plain binders. -/

/-- Logical right shift is division: `shr w x k = x / 2^k` for in-range
`x` (any shift amount; an overshifting `k` yields `0 = 0`). -/
theorem shr_eq_div (w : Nat) (x k : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w) :
    shr w x k = x / (2 : Int) ^ k.toNat := by
  have hto : (((BitVec.ofInt w x)).toNat : Int) = x :=
    toNat_ofInt_of_range w x low high
  simp only [shr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Int.natCast_div, hto, Nat.cast_pow]
  norm_num

/-- Masking with `2^k - 1` is reduction mod `2^k` for in-range `x`. The
mask must fit the width (`k ≤ w`) or `ofInt` would truncate it. -/
theorem band_two_pow_sub_one_eq_mod (w k : Nat) (x : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w) (hk : k ≤ w) :
    band w x ((2 : Int) ^ k - 1) = x % (2 : Int) ^ k := by
  have hpow : (((2 : Nat) ^ k : Nat) : Int) = (2 : Int) ^ k := by
    push_cast; rfl
  have h1 : (0 : Int) < 2 ^ k := by positivity
  have hle : (2 : Int) ^ k ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hk
  have hto : (((BitVec.ofInt w x)).toNat : Int) = x :=
    toNat_ofInt_of_range w x low high
  have hmask : (((BitVec.ofInt w ((2 : Int) ^ k - 1))).toNat : Int)
      = (2 : Int) ^ k - 1 :=
    toNat_ofInt_of_range w _ (by omega) (by omega)
  have hmnat : (BitVec.ofInt w ((2 : Int) ^ k - 1)).toNat = 2 ^ k - 1 := by
    omega
  have hxnat : (BitVec.ofInt w x).toNat = x.toNat := by omega
  simp only [band, BitVec.toNat_and, hmnat, hxnat,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Int.natCast_mod, Nat.cast_pow, Int.toNat_of_nonneg low]
  norm_num

/-- The curated identity set (the goals Verus's `bit_vector` mode is
typically asked for; each is a kernel-checked `BitVec` fact). -/
@[simp, grind] theorem band_zero (w : Nat) (x : Int) :
    band w x 0 = 0 := by simp [band]
@[simp, grind] theorem zero_band (w : Nat) (x : Int) :
    band w 0 x = 0 := by simp [band]
@[simp, grind] theorem bor_zero (w : Nat) (x : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w) : bor w x 0 = x := by
  have zero : BitVec.ofInt w 0 = 0#w := rfl
  simp only [bor, zero, BitVec.or_zero]
  exact toNat_ofInt_of_range w x low high
@[simp, grind] theorem bxor_self (w : Nat) (x : Int) :
    bxor w x x = 0 := by simp [bxor]
@[simp, grind] theorem band_self (w : Nat) (x : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w) : band w x x = x := by
  simp only [band, BitVec.and_self]
  exact toNat_ofInt_of_range w x low high

theorem ofInt_band (w : Nat) (a b : Int) :
    BitVec.ofInt w (band w a b) = BitVec.ofInt w a &&& BitVec.ofInt w b := by
  apply BitVec.eq_of_toNat_eq
  have h := toNat_ofInt_of_range w (band w a b) (band_nonneg w a b) (band_lt w a b)
  simp only [band] at h ⊢
  omega

theorem ofInt_bor (w : Nat) (a b : Int) :
    BitVec.ofInt w (bor w a b) = BitVec.ofInt w a ||| BitVec.ofInt w b := by
  apply BitVec.eq_of_toNat_eq
  have h := toNat_ofInt_of_range w (bor w a b) (bor_nonneg w a b) (bor_lt w a b)
  simp only [bor] at h ⊢
  omega

theorem ofInt_bxor (w : Nat) (a b : Int) :
    BitVec.ofInt w (bxor w a b) = BitVec.ofInt w a ^^^ BitVec.ofInt w b := by
  apply BitVec.eq_of_toNat_eq
  have h := toNat_ofInt_of_range w (bxor w a b) (bxor_nonneg w a b) (bxor_lt w a b)
  simp only [bxor] at h ⊢
  omega

theorem ofInt_allOnes (w : Nat) :
    BitVec.ofInt w ((2 : Int) ^ w - 1) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_allOnes]
  have hpos : (1 : Int) ≤ (2 : Int) ^ w := by
    have : (0 : Int) < (2 : Int) ^ w := by positivity
    omega
  have h := toNat_ofInt_of_range w ((2 : Int) ^ w - 1) (by omega) (by omega)
  have hpow : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by push_cast; rfl
  omega

theorem ofInt_allOnes_8 : BitVec.ofInt 8 255 = BitVec.allOnes 8 := ofInt_allOnes 8
theorem ofInt_allOnes_16 : BitVec.ofInt 16 65535 = BitVec.allOnes 16 := ofInt_allOnes 16
theorem ofInt_allOnes_32 : BitVec.ofInt 32 4294967295 = BitVec.allOnes 32 := ofInt_allOnes 32
theorem ofInt_allOnes_64 : BitVec.ofInt 64 18446744073709551615 = BitVec.allOnes 64 := ofInt_allOnes 64

theorem ofInt_zero (w : Nat) : BitVec.ofInt w 0 = 0#w := rfl

theorem eq_of_ofInt_eq (w : Nat) {a b : Int}
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ w)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ w)
    (h : BitVec.ofInt w a = BitVec.ofInt w b) : a = b := by
  have ha := toNat_ofInt_of_range w a ha0 ha1
  have hb := toNat_ofInt_of_range w b hb0 hb1
  rw [← ha, ← hb, h]

/-- Left shift is multiplication modulo `2^w` for in-range unsigned `x`. -/
theorem shl_eq_mul_mod (w : Nat) (x k : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w) :
    shl w x k = (x * (2 : Int) ^ k.toNat) % (2 : Int) ^ w := by
  have hto : (((BitVec.ofInt w x)).toNat : Int) = x :=
    toNat_ofInt_of_range w x low high
  simp only [shl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Int.natCast_mod, Int.natCast_mul, Nat.cast_pow, Nat.cast_pow, hto]
  norm_num

/-- Non-overflowing left shift is exact multiplication by `2^k`. -/
theorem shl_eq_mul (w : Nat) (x k : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w)
    (hbound : x * (2 : Int) ^ k.toNat < (2 : Int) ^ w) :
    shl w x k = x * (2 : Int) ^ k.toNat := by
  rw [shl_eq_mul_mod w x k low high]
  exact Int.emod_eq_of_lt (mul_nonneg low (by positivity)) hbound

private theorem nat_or_shiftLeft_eq_add (lo hi k : Nat) (hlo : lo < 2 ^ k) :
    lo ||| (hi <<< k) = lo + hi * 2 ^ k := by
  induction k generalizing lo with
  | zero =>
    have : lo = 0 := by omega
    subst this; simp
  | succ k ih =>
    have hdiv : (lo ||| (hi <<< (k + 1))) / 2 = (lo / 2) ||| (hi <<< k) := by
      rw [Nat.or_div_two]
      congr 1
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (by decide)]
    have hmod : (lo ||| (hi <<< (k + 1))) % 2 = lo % 2 := by
      have ht := Nat.testBit_or lo (hi <<< (k + 1)) 0
      rw [Nat.testBit_shiftLeft] at ht
      simp only [Nat.testBit_zero, Nat.not_le.mpr (Nat.zero_lt_succ k), decide_false,
        Bool.false_and, Bool.or_false] at ht
      rcases Nat.mod_two_eq_zero_or_one lo with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (lo ||| hi <<< (k + 1)) with h2 | h2 <;>
        simp_all
    have hstep := ih (lo / 2) (by rw [Nat.pow_succ] at hlo; omega)
    rw [hstep] at hdiv
    have hpow : hi * 2 ^ (k + 1) = (hi * 2 ^ k) * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    omega

/-- Disjoint bit-range OR equals addition: when `lo < 2^k` and `hi * 2^k < 2^w`,
`bor w lo (shl w hi k) = lo + hi * 2^k` (e.g. little-endian byte assembly). -/
theorem bor_shl_eq_add (w : Nat) (lo hi k : Int)
    (hlo0 : 0 ≤ lo) (hkw : k.toNat ≤ w)
    (hlo : lo < (2 : Int) ^ k.toNat)
    (hhi0 : 0 ≤ hi) (hhi : hi * (2 : Int) ^ k.toNat < (2 : Int) ^ w) :
    bor w lo (shl w hi k) = lo + hi * (2 : Int) ^ k.toNat := by
  have hpow_le : (2 : Int) ^ k.toNat ≤ (2 : Int) ^ w :=
    pow_le_pow_right₀ (by norm_num) hkw
  have hlo_w : lo < (2 : Int) ^ w := lt_of_lt_of_le hlo hpow_le
  have hpow_pos : (1 : Int) ≤ (2 : Int) ^ k.toNat := by
    have : (0 : Int) < (2 : Int) ^ k.toNat := by positivity
    omega
  have hhi_le : hi ≤ hi * (2 : Int) ^ k.toNat := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hpow_pos hhi0
  have hhi_w : hi < (2 : Int) ^ w := lt_of_le_of_lt hhi_le hhi
  have hshl : shl w hi k = hi * (2 : Int) ^ k.toNat :=
    shl_eq_mul w hi k hhi0 hhi_w hhi
  have hlo_nat : (BitVec.ofInt w lo).toNat = lo.toNat := by
    have := toNat_ofInt_of_range w lo hlo0 hlo_w; omega
  have hhi_nat : (BitVec.ofInt w (shl w hi k)).toNat = hi.toNat <<< k.toNat := by
    have h1 := toNat_ofInt_of_range w (shl w hi k) (shl_nonneg w hi k) (shl_lt w hi k)
    have h2 : ((hi.toNat * 2 ^ k.toNat : Nat) : Int) = hi * (2 : Int) ^ k.toNat := by
      push_cast; rw [Int.toNat_of_nonneg hhi0]
    rw [Nat.shiftLeft_eq]
    rw [hshl] at h1 ⊢
    rw [← h2] at h1 ⊢
    exact_mod_cast h1
  have hlo_lt_nat : lo.toNat < 2 ^ k.toNat := by
    have h1 : ((2 ^ k.toNat : Nat) : Int) = (2 : Int) ^ k.toNat := by push_cast; rfl
    omega
  simp only [bor, BitVec.toNat_or, hlo_nat, hhi_nat]
  rw [nat_or_shiftLeft_eq_add lo.toNat hi.toNat k.toNat hlo_lt_nat]
  push_cast
  rw [Int.toNat_of_nonneg hlo0, Int.toNat_of_nonneg hhi0]

/-- Bitwise NOT on an in-range unsigned `w`-bit integer equals `(2^w - 1) - x`. -/
theorem bxor_allOnes_eq_sub (w : Nat) (x : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w) :
    bxor w x ((2 : Int) ^ w - 1) = (2 : Int) ^ w - 1 - x := by
  simp only [bxor, ofInt_allOnes, BitVec.xor_allOnes, BitVec.toNat_not]
  have h := toNat_ofInt_of_range w x low high
  have hpow : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by push_cast; rfl
  have hlt : (BitVec.ofInt w x).toNat < 2 ^ w := BitVec.isLt _
  omega

/-- Numeral-friendly form of `bxor_allOnes_eq_sub`: matches concrete all-ones
literals (`255`, `65535`, `4294967295`, `18446744073709551615`) via an `omega`
side condition. -/
theorem bxor_mask_eq_sub (w : Nat) (x mask : Int)
    (low : 0 ≤ x) (high : x < (2 : Int) ^ w) (hmask : mask = (2 : Int) ^ w - 1) :
    bxor w x mask = mask - x := by
  subst hmask
  exact bxor_allOnes_eq_sub w x low high

/-- Masking a value with its own bitwise complement yields zero. -/
@[simp, grind =] theorem band_bxor_allOnes_self (w : Nat) (x : Int) :
    band w x (bxor w x ((2 : Int) ^ w - 1)) = 0 := by
  change ((BitVec.ofInt w x &&& BitVec.ofInt w (bxor w x ((2 : Int) ^ w - 1))).toNat : Int) = 0
  rw [ofInt_bxor, ofInt_allOnes, BitVec.xor_allOnes, BitVec.and_not_self]
  rfl

/-- Fixed-width literal specializations of `band_bxor_allOnes_self` so `simp`/`grind`
match the numeral masks emitted for `u8`/`u16`/`u32`/`u64` bitwise NOT. -/
@[simp, grind =] theorem band_bxor_allOnes_self_8 (x : Int) :
    band 8 x (bxor 8 x 255) = 0 := band_bxor_allOnes_self 8 x
@[simp, grind =] theorem band_bxor_allOnes_self_16 (x : Int) :
    band 16 x (bxor 16 x 65535) = 0 := band_bxor_allOnes_self 16 x
@[simp, grind =] theorem band_bxor_allOnes_self_32 (x : Int) :
    band 32 x (bxor 32 x 4294967295) = 0 := band_bxor_allOnes_self 32 x
@[simp, grind =] theorem band_bxor_allOnes_self_64 (x : Int) :
    band 64 x (bxor 64 x 18446744073709551615) = 0 := band_bxor_allOnes_self 64 x

/-- Clearing bits with `!b` and then masking by `b` yields zero. -/
@[simp, grind =] theorem band_band_bxor_allOnes_eq_zero (w : Nat) (a b : Int) :
    band w (band w a (bxor w b ((2 : Int) ^ w - 1))) b = 0 := by
  change ((BitVec.ofInt w (band w a (bxor w b ((2 : Int) ^ w - 1))) &&& BitVec.ofInt w b).toNat : Int) = 0
  rw [ofInt_band, ofInt_bxor, ofInt_allOnes, BitVec.xor_allOnes]
  have h : (BitVec.ofInt w a &&& ~~~BitVec.ofInt w b) &&& BitVec.ofInt w b = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases (BitVec.ofInt w a).getLsbD i <;> cases (BitVec.ofInt w b).getLsbD i <;> rfl
  rw [h]; rfl

@[simp, grind =] theorem band_band_bxor_allOnes_eq_zero_8 (a b : Int) :
    band 8 (band 8 a (bxor 8 b 255)) b = 0 := band_band_bxor_allOnes_eq_zero 8 a b
@[simp, grind =] theorem band_band_bxor_allOnes_eq_zero_16 (a b : Int) :
    band 16 (band 16 a (bxor 16 b 65535)) b = 0 := band_band_bxor_allOnes_eq_zero 16 a b
@[simp, grind =] theorem band_band_bxor_allOnes_eq_zero_32 (a b : Int) :
    band 32 (band 32 a (bxor 32 b 4294967295)) b = 0 := band_band_bxor_allOnes_eq_zero 32 a b
@[simp, grind =] theorem band_band_bxor_allOnes_eq_zero_64 (a b : Int) :
    band 64 (band 64 a (bxor 64 b 18446744073709551615)) b = 0 :=
  band_band_bxor_allOnes_eq_zero 64 a b

/-- Clearing the `m`-masked bits of `a` (`a & !(a & m)`) leaves no `m` bits set. -/
@[simp, grind =] theorem band_band_bxor_allOnes_mask (w : Nat) (a m : Int) :
    band w (band w a (bxor w (band w a m) ((2 : Int) ^ w - 1))) m = 0 := by
  change ((BitVec.ofInt w (band w a (bxor w (band w a m) ((2 : Int) ^ w - 1))) &&& BitVec.ofInt w m).toNat : Int) = 0
  rw [ofInt_band, ofInt_bxor, ofInt_band, ofInt_allOnes, BitVec.xor_allOnes]
  have h : (BitVec.ofInt w a &&& ~~~(BitVec.ofInt w a &&& BitVec.ofInt w m)) &&& BitVec.ofInt w m = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases (BitVec.ofInt w a).getLsbD i <;> cases (BitVec.ofInt w m).getLsbD i <;> rfl
  rw [h]; rfl

@[simp, grind =] theorem band_band_bxor_allOnes_mask_8 (a m : Int) :
    band 8 (band 8 a (bxor 8 (band 8 a m) 255)) m = 0 := band_band_bxor_allOnes_mask 8 a m
@[simp, grind =] theorem band_band_bxor_allOnes_mask_16 (a m : Int) :
    band 16 (band 16 a (bxor 16 (band 16 a m) 65535)) m = 0 := band_band_bxor_allOnes_mask 16 a m
@[simp, grind =] theorem band_band_bxor_allOnes_mask_32 (a m : Int) :
    band 32 (band 32 a (bxor 32 (band 32 a m) 4294967295)) m = 0 :=
  band_band_bxor_allOnes_mask 32 a m
@[simp, grind =] theorem band_band_bxor_allOnes_mask_64 (a m : Int) :
    band 64 (band 64 a (bxor 64 (band 64 a m) 18446744073709551615)) m = 0 :=
  band_band_bxor_allOnes_mask 64 a m

/-- Disjoint low/high bit ranges have zero intersection: if `0 ≤ x < 2^k` and
`m` is a multiple of `2^k` (`k ≤ w`), then `band w x m = 0`. -/
theorem band_of_lt_pow_mul (w k : Nat) (x m : Int)
    (hx0 : 0 ≤ x) (hx : x < (2 : Int) ^ k) (hkw : k ≤ w)
    (hm : m % (2 : Int) ^ k = 0) :
    band w x m = 0 := by
  have hpow_le : (2 : Int) ^ k ≤ (2 : Int) ^ w := pow_le_pow_right₀ (by norm_num) hkw
  have hx_nat : (BitVec.ofInt w x).toNat = x.toNat := by
    have := toNat_ofInt_of_range w x hx0 (lt_of_lt_of_le hx hpow_le); omega
  have hx_lt : x.toNat < 2 ^ k := by
    have h1 : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by push_cast; rfl
    omega
  have hm_div : (BitVec.ofInt w m).toNat % 2 ^ k = 0 := by
    have hto : (BitVec.ofInt w m).toNat = (m % (2 : Int) ^ w).toNat := by
      simp [BitVec.toNat_ofInt]
    rw [hto]
    have hpow_dvd : (2 : Int) ^ k ∣ (2 : Int) ^ w := pow_dvd_pow 2 hkw
    have hmod_int : (m % (2 : Int) ^ w) % (2 : Int) ^ k = 0 := by
      rw [Int.emod_emod_of_dvd _ hpow_dvd, hm]
    have hnn : 0 ≤ m % (2 : Int) ^ w := Int.emod_nonneg m (by positivity)
    have hcast : (((m % (2 : Int) ^ w).toNat % 2 ^ k : Nat) : Int) = 0 := by
      rw [Int.natCast_mod, Int.toNat_of_nonneg hnn]
      simpa using hmod_int
    exact_mod_cast hcast
  have hzero : (BitVec.ofInt w x &&& BitVec.ofInt w m).toNat = 0 := by
    rw [BitVec.toNat_and, hx_nat]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    by_cases hik : i < k
    · have hmd : 2 ^ k ∣ (BitVec.ofInt w m).toNat := Nat.dvd_of_mod_eq_zero hm_div
      rcases hmd with ⟨q, hq⟩
      rw [hq, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      have : ¬(i ≥ k) := by omega
      simp [this]
    · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le hx_lt hpow
      simp [Nat.testBit_lt_two_pow hlt]
  simp only [band, hzero]; rfl

/-- XORing a value `d` disjoint from mask `m` before clearing `a & m` still
clears all `m` bits (`((a ^ d) & !(a & m)) & m = 0`). -/
theorem band_band_bxor_allOnes_of_band_eq (w : Nat) (h1 d m : Int)
    (hd : band w d m = 0) :
    band w (band w (bxor w h1 d) (bxor w (band w h1 m) ((2 : Int) ^ w - 1))) m = 0 := by
  have hdm : BitVec.ofInt w d &&& BitVec.ofInt w m = 0#w := by
    apply BitVec.eq_of_toNat_eq
    simp only [band] at hd
    change (BitVec.ofInt w d &&& BitVec.ofInt w m).toNat = 0
    omega
  change ((BitVec.ofInt w (band w (bxor w h1 d) (bxor w (band w h1 m) ((2 : Int) ^ w - 1))) &&& BitVec.ofInt w m).toNat : Int) = 0
  rw [ofInt_band, ofInt_bxor, ofInt_bxor, ofInt_band, ofInt_allOnes, BitVec.xor_allOnes]
  have hres : ((BitVec.ofInt w h1 ^^^ BitVec.ofInt w d) &&& ~~~(BitVec.ofInt w h1 &&& BitVec.ofInt w m)) &&& BitVec.ofInt w m = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hdi : (BitVec.ofInt w d &&& BitVec.ofInt w m).getLsbD i = false := by
      rw [hdm]; exact BitVec.getLsbD_zero
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and] at hdi ⊢
    cases hm_b : (BitVec.ofInt w m).getLsbD i <;>
    cases hd_b : (BitVec.ofInt w d).getLsbD i <;>
    cases ha_b : (BitVec.ofInt w h1).getLsbD i <;>
    simp_all
  rw [hres]; rfl

/-- 32-bit specialization of `band_band_bxor_allOnes_of_band_eq` for `u32`
bit-clearing steps (e.g. SysV ELF symbol hashing `((h1 ^ (g >> 24)) & !g) & 0xf0000000 = 0`). -/
@[simp, grind =] theorem band_band_bxor_allOnes_of_band_eq_32 (h1 d m : Int)
    (hd : band 32 d m = 0) :
    band 32 (band 32 (bxor 32 h1 d) (bxor 32 (band 32 h1 m) 4294967295)) m = 0 :=
  band_band_bxor_allOnes_of_band_eq 32 h1 d m hd

/-- Disjoint low-byte shift right (`shr 32 x 24 < 256`) has zero intersection
with any mask whose low 8 bits are zero (`m % 256 = 0`). -/
@[simp, grind =] theorem band_shr24_32_of_mod256 (x m : Int)
    (hm : m % 256 = 0) :
    band 32 (shr 32 x 24) m = 0 := by
  have hx0 : 0 ≤ shr 32 x 24 := shr_nonneg 32 x 24
  have hxlt : shr 32 x 24 < (2 : Int) ^ 8 := by
    have hdiv := shr_eq_div 32 (x % (2 : Int) ^ 32) 24
      (Int.emod_nonneg x (by positivity)) (Int.emod_lt_of_pos x (by positivity))
    have hbv : BitVec.ofInt 32 x = BitVec.ofInt 32 (x % (2 : Int) ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofInt]
    have hshr : shr 32 x 24 = shr 32 (x % (2 : Int) ^ 32) 24 := by
      simp only [shr, hbv]
    rw [hshr, hdiv]
    have hnn := Int.emod_nonneg x (show ((2 : Int) ^ 32) ≠ 0 by decide)
    have hlt := Int.emod_lt_of_pos x (show (0 : Int) < (2 : Int) ^ 32 by decide)
    simp only [Int.reduceToNat, Int.reducePow] at hnn hlt ⊢
    omega
  exact band_of_lt_pow_mul 32 8 (shr 32 x 24) m hx0 hxlt (by omega) (by simpa using hm)

/-- Bit-subset transitivity: if `a & !b = 0` and `b & !c = 0`, then `a & !c = 0`. -/
theorem band_bxor_allOnes_trans (w : Nat) (a b c : Int)
    (hab : band w a (bxor w b ((2 : Int) ^ w - 1)) = 0)
    (hbc : band w b (bxor w c ((2 : Int) ^ w - 1)) = 0) :
    band w a (bxor w c ((2 : Int) ^ w - 1)) = 0 := by
  have toZero : ∀ x y : Int, band w x (bxor w y ((2 : Int) ^ w - 1)) = 0 →
      BitVec.ofInt w x &&& ~~~BitVec.ofInt w y = 0#w := fun x y h => by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofInt w x &&& BitVec.ofInt w (bxor w y ((2 : Int) ^ w - 1))).toNat = 0 := by
      simp only [band] at h; omega
    rwa [ofInt_bxor, ofInt_allOnes, BitVec.xor_allOnes] at h1
  have h1 := toZero a b hab
  have h2 := toZero b c hbc
  change ((BitVec.ofInt w a &&& BitVec.ofInt w (bxor w c ((2 : Int) ^ w - 1))).toNat : Int) = 0
  rw [ofInt_bxor, ofInt_allOnes, BitVec.xor_allOnes]
  have h3 : BitVec.ofInt w a &&& ~~~BitVec.ofInt w c = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi1 : (BitVec.ofInt w a &&& ~~~BitVec.ofInt w b).getLsbD i = false := by
      rw [h1]; exact BitVec.getLsbD_zero
    have hi2 : (BitVec.ofInt w b &&& ~~~BitVec.ofInt w c).getLsbD i = false := by
      rw [h2]; exact BitVec.getLsbD_zero
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and] at hi1 hi2 ⊢
    cases ha : (BitVec.ofInt w a).getLsbD i <;>
    cases hb : (BitVec.ofInt w b).getLsbD i <;>
    cases hc : (BitVec.ofInt w c).getLsbD i <;> simp_all
  rw [h3]; rfl

/-- Masking an in-range unsigned `w`-bit integer with any contiguous bit-field
mask `[lo, hi)` (`mask = 2^hi - 2^lo`, `lo ≤ hi ≤ w`) extracts
`((x % 2^hi) / 2^lo) * 2^lo`. Covers low masks (`lo = 0`), page-table address
masks (`0x0000_ffff_ffff_f000`, `0x0000_ffff_ffe0_0000`), and reserved-bit
masks (`0x7fff_0000_0000_0000`, `0x0000_0000_001f_e000`). -/
theorem band_contiguous_mask_eq (w lo hi : Nat) (x mask : Int)
    (hx0 : 0 ≤ x) (hx : x < (2 : Int) ^ w)
    (hlo : lo ≤ hi) (hhi : hi ≤ w)
    (hmask : mask = (2 : Int) ^ hi - (2 : Int) ^ lo) :
    band w x mask = ((x % (2 : Int) ^ hi) / (2 : Int) ^ lo) * (2 : Int) ^ lo := by
  subst hmask
  have hpow_lo_le : (2 : Int) ^ lo ≤ (2 : Int) ^ hi := pow_le_pow_right₀ (by norm_num) hlo
  have hpow_hi_le : (2 : Int) ^ hi ≤ (2 : Int) ^ w := pow_le_pow_right₀ (by norm_num) hhi
  have hpow_lo_pos : (0 : Int) < (2 : Int) ^ lo := by positivity
  have hx_nat : (BitVec.ofInt w x).toNat = x.toNat := by
    have := toNat_ofInt_of_range w x hx0 hx; omega
  have hm_nat : (BitVec.ofInt w ((2 : Int) ^ hi - (2 : Int) ^ lo)).toNat = 2 ^ hi - 2 ^ lo := by
    have hm0 : 0 ≤ (2 : Int) ^ hi - (2 : Int) ^ lo := by omega
    have hm1 : (2 : Int) ^ hi - (2 : Int) ^ lo < (2 : Int) ^ w := by omega
    have hto := toNat_ofInt_of_range w _ hm0 hm1
    have hp1 : ((2 ^ hi : Nat) : Int) = (2 : Int) ^ hi := by push_cast; rfl
    have hp2 : ((2 ^ lo : Nat) : Int) = (2 : Int) ^ lo := by push_cast; rfl
    have hle_n : 2 ^ lo ≤ 2 ^ hi := Nat.pow_le_pow_right (by decide) hlo
    omega
  have hmask_bit : ∀ i : Nat, (2 ^ hi - 2 ^ lo).testBit i = (decide (lo ≤ i) && decide (i < hi)) := by
    intro i
    have hsub : 2 ^ hi - 2 ^ lo = (2 ^ (hi - lo) - 1) <<< lo := by
      rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hlo]
    rw [hsub, Nat.testBit_shiftLeft]
    by_cases h1 : lo ≤ i
    · simp only [h1, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
      have : (i - lo < hi - lo) ↔ (i < hi) := by omega
      simp [this]
    · simp [h1]
  have hrhs_nat : (x.toNat &&& (2 ^ hi - 2 ^ lo)) = ((x.toNat % 2 ^ hi) / 2 ^ lo) * 2 ^ lo := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, hmask_bit i]
    have hmul : ((x.toNat % 2 ^ hi) / 2 ^ lo) * 2 ^ lo = ((x.toNat % 2 ^ hi) / 2 ^ lo) <<< lo := by
      rw [Nat.shiftLeft_eq]
    rw [hmul, Nat.testBit_shiftLeft]
    by_cases h1 : lo ≤ i
    · simp only [h1, decide_true, Bool.true_and]
      rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.sub_add_cancel h1]
      cases decide (i < hi) <;> simp
    · simp [h1]
  have hlhs : band w x ((2 : Int) ^ hi - (2 : Int) ^ lo) = ((x.toNat &&& (2 ^ hi - 2 ^ lo) : Nat) : Int) := by
    simp only [band, BitVec.toNat_and, hx_nat, hm_nat]
  rw [hlhs, hrhs_nat]
  have hxcast : (x.toNat : Int) = x := Int.toNat_of_nonneg hx0
  have hp1 : ((2 ^ hi : Nat) : Int) = (2 : Int) ^ hi := by push_cast; rfl
  have hp2 : ((2 ^ lo : Nat) : Int) = (2 : Int) ^ lo := by push_cast; rfl
  rw [Int.natCast_mul, Int.natCast_div, Int.natCast_mod, hxcast, hp1, hp2]

/-- Disjoint bit-range OR equals addition: when `hi` is a multiple of `2^k`
(`0 ≤ hi < 2^w`) and `0 ≤ lo < 2^k` (`k ≤ w`), `bor w hi lo = hi + lo`. -/
theorem bor_of_mod_pow_eq_add (w k : Nat) (hi lo : Int)
    (hhi0 : 0 ≤ hi) (hhiw : hi < (2 : Int) ^ w) (hmod : hi % (2 : Int) ^ k = 0)
    (hlo0 : 0 ≤ lo) (hlok : lo < (2 : Int) ^ k) (hkw : k ≤ w) :
    bor w hi lo = hi + lo := by
  have hpow_le : (2 : Int) ^ k ≤ (2 : Int) ^ w := pow_le_pow_right₀ (by norm_num) hkw
  have hlow : lo < (2 : Int) ^ w := lt_of_lt_of_le hlok hpow_le
  have hhi_nat : (BitVec.ofInt w hi).toNat = hi.toNat := by
    have := toNat_ofInt_of_range w hi hhi0 hhiw; omega
  have hlo_nat : (BitVec.ofInt w lo).toNat = lo.toNat := by
    have := toNat_ofInt_of_range w lo hlo0 hlow; omega
  have hlo_lt : lo.toNat < 2 ^ k := by
    have hp : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by push_cast; rfl
    omega
  have hhi_div : hi.toNat = (hi.toNat / 2 ^ k) <<< k := by
    have hp : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by push_cast; rfl
    have hcast : (((hi.toNat % 2 ^ k : Nat) : Int)) = 0 := by
      rw [Int.natCast_mod, Int.toNat_of_nonneg hhi0, hp, hmod]
    have hmodn : hi.toNat % 2 ^ k = 0 := by exact_mod_cast hcast
    rw [Nat.shiftLeft_eq]
    have := Nat.div_add_mod hi.toNat (2 ^ k)
    rw [hmodn, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  simp only [bor, BitVec.toNat_or, hhi_nat, hlo_nat]
  rw [Nat.or_comm, hhi_div, nat_or_shiftLeft_eq_add lo.toNat (hi.toNat / 2 ^ k) k hlo_lt, ← Nat.shiftLeft_eq, ← hhi_div]
  push_cast
  rw [Int.toNat_of_nonneg hhi0, Int.toNat_of_nonneg hlo0]
  omega

/-- Symmetric disjoint bit-range OR: when `0 ≤ lo < 2^k` and `hi` is a multiple
of `2^k` (`0 ≤ hi < 2^w`, `k ≤ w`), `bor w lo hi = lo + hi`. -/
theorem bor_of_lt_pow_mod_eq_add (w k : Nat) (lo hi : Int)
    (hlo0 : 0 ≤ lo) (hlok : lo < (2 : Int) ^ k)
    (hhi0 : 0 ≤ hi) (hhiw : hi < (2 : Int) ^ w) (hmod : hi % (2 : Int) ^ k = 0)
    (hkw : k ≤ w) :
    bor w lo hi = lo + hi := by
  have hcomm : bor w lo hi = bor w hi lo := by
    simp only [bor, BitVec.or_comm]
  rw [hcomm, bor_of_mod_pow_eq_add w k hi lo hhi0 hhiw hmod hlo0 hlok hkw]
  omega

end Bits

/-- Model of Verus `&str` (`StrSlice`): the underlying character data.
Only the type and its literals are lowered today (opaque, contract-free
passing — e.g. `core::fmt::Formatter::write_str`); no string operation
enters the fragment, so nothing beyond constructor injectivity — which
Verus's own string theory also provides on literals — is derivable. -/
structure StrSlice where
  raw : String
  deriving Inhabited, DecidableEq, Repr

def inUnsignedRange (bits : Nat) (x : Int) : Prop :=
  0 ≤ x ∧ x < 2 ^ bits

def inSignedRange (bits : Nat) (x : Int) : Prop :=
  -(2 ^ (bits - 1) : Nat) ≤ x ∧ x < 2 ^ (bits - 1)

instance (bits : Nat) (x : Int) : Decidable (inUnsignedRange bits x) :=
  inferInstanceAs (Decidable (0 ≤ x ∧ x < 2 ^ bits))

instance (bits : Nat) (x : Int) : Decidable (inSignedRange bits x) :=
  inferInstanceAs (Decidable (-(2 ^ (bits - 1) : Nat) ≤ x ∧ x < 2 ^ (bits - 1)))

instance (s : Seq Int) (bits : Nat) :
    Decidable (∀ (i : Int), ((0 ≤ i) ∧ (i < s.len)) → inUnsignedRange bits (s.index i)) :=
  Seq.decidableForallIndex s (inUnsignedRange bits)

instance (s : Seq Int) (bits : Nat) :
    Decidable (∀ (i : Int), ((0 ≤ i) ∧ (i < s.len)) → inSignedRange bits (s.index i)) :=
  Seq.decidableForallIndex s (inSignedRange bits)

instance (s : Seq Int) :
    Decidable (∀ (i : Int), ((0 ≤ i) ∧ (i < s.len)) → 0 ≤ s.index i) :=
  Seq.decidableForallIndex s (fun x => 0 ≤ x)

instance (s : Seq Int) :
    Decidable (∀ (i : Int), ((0 ≤ i) ∧ (i < s.len)) → (0 ≤ s.index i) ∧ (s.index i < usizeMod)) :=
  Seq.decidableForallIndex s (fun x => (0 ≤ x) ∧ (x < usizeMod))

instance (s : Seq Int) :
    Decidable (∀ (i : Int), ((0 ≤ i) ∧ (i < s.len)) →
      ((0 - (usizeMod / 2)) ≤ s.index i) ∧ (s.index i < (usizeMod / 2))) :=
  Seq.decidableForallIndex s (fun x => ((0 - (usizeMod / 2)) ≤ x) ∧ (x < (usizeMod / 2)))

/- `grind` may unfold the range predicates: quantified contract facts
(exec-closure contracts, container element facts) carry range guards
that e-matching must discharge at instantiation time. -/
attribute [grind] inUnsignedRange inSignedRange
end Vermilion
