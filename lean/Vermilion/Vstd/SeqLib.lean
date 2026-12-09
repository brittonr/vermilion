import Vermilion.Vstd.Seq
import Vermilion.Vstd.Multiset

/-! # `vstd::seq_lib` — the Vermilion mirror

The extended `Seq` surface (`first`/`last`/`drop_last`/`drop_first`/
`remove`/`contains`, the `to_multiset` bridge) mirroring `vstd::seq_lib`,
reopening namespace `Vermilion.Seq`. Deferred (not required by the
merge-sort acceptance test — the corresponding vstd lemmas enter as
droppable hints): the `remove` half of `to_multiset_ensures`,
`sorted_by`/`lemma_sorted_unique` (spec-closure comparators). -/

namespace Vermilion

namespace Seq

/-! ### The wider `vstd::seq`/`vstd::seq_lib` spec-fn surface

Model definitions mirroring vstd's spec fns beyond the base operations,
each faithful to the vstd body (which is itself defined over subrange/
index/add). Twins reference these as `Vermilion.Seq.*`; the vstd mirror
registry (`Vermilion/Vstd/Registry.lean`) maps the vstd paths here. -/

/-- vstd `Seq::first` = `self[0]`. An `open` spec fn in vstd, so Verus
unfolds it everywhere; `@[grind]` lets the ladder do the same. -/
@[grind] def first [Inhabited α] (s : Seq α) : α := s.index 0

/-- vstd `Seq::last` = `self[len - 1]` (`open`, unfolded by `grind`). -/
@[grind] def last [Inhabited α] (s : Seq α) : α := s.index (s.len - 1)

/-- vstd `Seq::drop_last` = `subrange(0, len - 1)`. -/
def dropLast (s : Seq α) : Seq α := s.subrange 0 (s.len - 1)

/-- vstd `Seq::drop_first` = `subrange(1, len)`. -/
def dropFirst (s : Seq α) : Seq α := s.subrange 1 s.len

/-- vstd `Seq::remove i` = `subrange(0, i) + subrange(i + 1, len)`. -/
def remove (s : Seq α) (i : Int) : Seq α :=
  (s.subrange 0 i).add (s.subrange (i + 1) s.len)

/-- vstd `Seq::insert i a` = `subrange(0, i).push(a) + subrange(i, len)`
(the `Vec::insert` view). -/
def insert (s : Seq α) (i : Int) (a : α) : Seq α :=
  ((s.subrange 0 i).push a).add (s.subrange i s.len)

/-- vstd `Seq::map f` = `Seq::new(len, |i| f(i, self[i]))` (an `open` spec
fn; `f` takes the index and the element). -/
def map [Inhabited α] [Inhabited β] (s : Seq α) (f : Int → α → β) : Seq β :=
  Seq.new s.len (fun i => f i (s.index i))

@[simp, grind =] theorem len_map [Inhabited α] [Inhabited β] (s : Seq α)
    (f : Int → α → β) : (s.map f).len = s.len := by
  simp only [map]; exact len_new _ _ (len_nonneg s)

@[simp, grind =] theorem index_map [Inhabited α] [Inhabited β] (s : Seq α)
    (f : Int → α → β) (i : Int) (low : 0 ≤ i) (high : i < s.len) :
    (s.map f).index i = f i (s.index i) := by
  simp only [map]; exact index_new _ _ i low high

/-- vstd `Seq::contains needle` = `∃ i, 0 ≤ i < len ∧ self[i] = needle`. -/
@[grind] def contains [Inhabited α] (s : Seq α) (x : α) : Prop :=
  ∃ i : Int, (0 ≤ i ∧ i < s.len) ∧ s.index i = x

/-- vstd `Seq::sort_by leq`: the sequence sorted by the comparator `leq`.
vstd defines it as a CLOSED recursive merge sort but characterizes it
ONLY through `lemma_sort_by_ensures` (sorted permutation) and
`lemma_sorted_unique` — both vstd-PROVED proof fns, assumed at their call
sites like any external contract. We model `sort_by` abstractly (an
opaque total function); its behaviour reaches obligations through those
assumed lemmas, not this definition. Reproving the vstd lemmas here is out
of scope — vstd's own proof of `lemma_sorted_unique` uses Hilbert
`choose`. -/
opaque sortBy [Inhabited α] (s : Seq α) (leq : α → α → Prop) : Seq α

/-- vstd `Seq::filter pred`: the elements satisfying `pred`, in order.

vstd defines `filter` by recursion from the END of the sequence:

```
if self.len() == 0 {
    self
} else {
    let subseq = self.drop_last().filter(pred);
    if pred(self.last()) { subseq.push(self.last()) } else { subseq }
}
```

and marks it `#[verifier::opaque]`, so Verus reasons about it only through
lemmas unless the user reveals it. This model is `List.filter`, a fold from
the FRONT. The two definitions agree exactly — not merely in length:
`filter_push` below is the recursive step of that body for the nonempty
sequence `s.drop_last().push(s.last) = s`, and `filter_dropLast` restates
the body verbatim; with `filter_empty` those equations determine the same
function on every sequence.

Four lemmas are always in scope (`group_seq_lib_default`):
`lemma_filter_len`, `lemma_filter_pred`, `lemma_filter_contains` and
`filter_distributes_over_add`. They are the simp/grind facts below; the
definition itself is neither, so the ladder sees `filter` exactly as far
as an un-`reveal`ed Verus proof does. The reverse membership direction
(`lemma_filter_contains_rev`) and the two push lemmas
(`lemma_filter_push`, `lemma_filter_len_push`) live in vstd's opt-in
`group_seq_extra`, so their mirrors carry no simp/grind attribute and are
reached only through an explicit `broadcast use group_seq_extra`.

Broadcasting an individual generic lemma (`broadcast use
Seq::lemma_filter_push`) is not the route here: the adapter lowers a
single-lemma broadcast to an assume of the lemma's quantified vstd fact,
which for these lemmas carries a free element type and an `iteP` over an
arbitrary predicate — Lean then needs a `Decidable (pred elem)` instance
for a type variable. The group statement is the scoped hint channel. A
single lemma can also be used through a concrete call at a monomorphic
instantiation, which the adapter lowers to the instantiated vstd fact (no
free predicate type); c273 uses the group for the push lemmas and such a
call for `lemma_filter_contains_rev`.

The model is `List.filter` with the predicate decided classically (a spec
predicate is a `Prop`), hence `noncomputable`: the registry lists the path
in `noncomputableSpecFns`, and definitions applying it are emitted
`noncomputable` in turn.

The rest of vstd's `Seq` filter surface is deliberately NOT mirrored by
this fragment: `lemma_all_neg_filter_empty`, `lemma_filter_prepend`,
`lemma_filter_eq_filter_alt`, `lemma_filter_monotone`,
`lemma_filter_take_len`, and the `filter_map` family (`filter_map`,
`lemma_filter_map_contains`, `lemma_filter_map_singleton`,
`lemma_filter_map_take_succ`) together with `filter_alt`. They are true
of this model and can be added with their own vstd paths; none is in the
always-on group, so no obligation here relies on them. -/
noncomputable def filter (s : Seq α) (p : α → Prop) : Seq α :=
  List.filter (fun x => @decide (p x) (Classical.propDecidable _)) s

/-- Membership in a filtered sequence, in `List` terms. -/
private theorem mem_filter (s : Seq α) (p : α → Prop) (x : α) :
    x ∈ (s.filter p : List α) ↔ x ∈ (s : List α) ∧ p x := by
  simp [filter]

/-- vstd `lemma_filter_len`: filtering cannot grow a sequence. -/
@[simp] theorem len_filter_le (s : Seq α) (p : α → Prop) :
    (s.filter p).len ≤ s.len := by
  simp only [filter, len]
  exact_mod_cast List.length_filter_le _ s

grind_pattern len_filter_le => (s.filter p).len

/-- vstd `lemma_filter_pred`: every kept element satisfies the predicate. -/
theorem filter_pred [Inhabited α] (s : Seq α) (p : α → Prop) (i : Int)
    (low : 0 ≤ i) (high : i < (s.filter p).len) : p ((s.filter p).index i) :=
  ((mem_filter s p _).mp (index_mem (s.filter p) i low high)).2

grind_pattern filter_pred => (s.filter p).index i

/-- vstd `lemma_filter_contains`: every element satisfying the predicate
is kept. -/
theorem filter_contains [Inhabited α] (s : Seq α) (p : α → Prop) (i : Int)
    (low : 0 ≤ i) (high : i < s.len) (holds : p (s.index i)) :
    (s.filter p).contains (s.index i) := by
  have member : s.index i ∈ (s.filter p : List α) :=
    (mem_filter s p _).mpr ⟨index_mem s i low high, holds⟩
  obtain ⟨n, hn, hval⟩ := List.mem_iff_getElem.mp member
  refine ⟨(n : Int), ⟨Int.natCast_nonneg n, ?_⟩, ?_⟩
  · simp only [len]; exact_mod_cast hn
  · simp only [index, if_pos (Int.natCast_nonneg n), Int.toNat_natCast,
      List.getD_eq_getElem _ default hn]
    exact hval

grind_pattern filter_contains => s.filter p, s.index i

/-- vstd `lemma_filter_contains_rev`: a kept element was in the original
sequence — the reverse direction of `filter_contains`. vstd states this
as a separate broadcast lemma in the opt-in `group_seq_extra` (it is not
one of `filter_lemma`'s three conjuncts). -/
theorem filter_contains_rev [Inhabited α] (s : Seq α) (p : α → Prop)
    (x : α) (h : (s.filter p).contains x) : s.contains x := by
  obtain ⟨i, ⟨low, high⟩, hval⟩ := h
  have hmem : x ∈ (s : List α) := by
    rw [← hval]
    exact ((mem_filter s p _).mp (index_mem (s.filter p) i low high)).1
  obtain ⟨n, hn, hvaln⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨(n : Int), ⟨Int.natCast_nonneg n, ?_⟩, ?_⟩
  · simp only [len]; exact_mod_cast hn
  · simp only [index, if_pos (Int.natCast_nonneg n), Int.toNat_natCast,
      List.getD_eq_getElem _ default hn]
    exact hvaln

/-- vstd `filter_distributes_over_add`. -/
@[simp, grind =] theorem filter_add (a b : Seq α) (p : α → Prop) :
    (a.add b).filter p = (a.filter p).add (b.filter p) := by
  simp [filter, add]

/-- Filtering the empty sequence: what `lemma_filter_len` and sequence
extensionality give Verus. -/
@[simp, grind =] theorem filter_empty (p : α → Prop) :
    (empty : Seq α).filter p = empty := rfl

open Classical in
/-- The `push` step of vstd's defining recursion for `filter`: an element
is appended iff the predicate keeps it. This is not a global simp/grind
fact — vstd has it only through the opt-in `lemma_filter_push` — so an
obligation gets it through an explicit `broadcast use group_seq_extra`
(the registry maps the group to this theorem), never from the definition.
Broadcasting the individual generic lemma instead lowers to the lemma's
quantified vstd fact, whose free predicate type needs a `Decidable
(pred elem)` instance; the group hint avoids that. -/
theorem filter_push (s : Seq α) (x : α) (p : α → Prop) :
    (s.push x).filter p =
      if p x then (s.filter p).push x else s.filter p := by
  by_cases h : p x
  · have hx : @decide (p x) (Classical.propDecidable _) = true :=
      decide_eq_true h
    simp [push, filter, List.filter_append, hx, h]
  · have hx : @decide (p x) (Classical.propDecidable _) = false :=
      decide_eq_false h
    simp [push, filter, List.filter_append, hx, h]

open Classical in
/-- vstd `lemma_filter_len_push`: pushing one element grows the filter by
one iff the predicate keeps it. Like `filter_push`, opt-in only. -/
theorem len_filter_push (s : Seq α) (p : α → Prop) (x : α) :
    ((s.push x).filter p).len =
      (s.filter p).len + (if p x then 1 else 0) := by
  rw [filter_push]
  by_cases h : p x <;> simp [h, len_push]

/-- `drop_last` plus `last` reconstructs a nonempty sequence. -/
theorem push_last_dropLast [Inhabited α] (s : Seq α) (h : s.len ≠ 0) :
    s.dropLast.push s.last = s := by
  have hnn := len_nonneg s
  have hpos : 0 < s.len := by omega
  simp only [dropLast, last]
  rw [subrange_push s 0 (s.len - 1) (by omega) (by omega) (by omega)]
  rw [show s.len - 1 + 1 = s.len by omega, subrange_all]

open Classical in
/-- vstd's defining body for `filter`, verbatim (for a nonempty `s`):
recurse on `drop_last` and append the last element iff the predicate holds.
With `filter_empty` and `filter_push` this pins the fold model to the same
function vstd defines, not merely to one with the same length. -/
theorem filter_dropLast [Inhabited α] (s : Seq α) (p : α → Prop)
    (h : s.len ≠ 0) :
    s.filter p =
      if p s.last then (s.dropLast.filter p).push s.last
      else s.dropLast.filter p := by
  calc
    s.filter p = (s.dropLast.push s.last).filter p := by
      rw [push_last_dropLast s h]
    _ = if p s.last then (s.dropLast.filter p).push s.last
          else s.dropLast.filter p := filter_push s.dropLast s.last p

/-- vstd's deprecated `filter_lemma`: the three always-on facts as one
conjunction. The individual mirrors are `filter_pred`, `filter_contains`
and `len_filter_le`; this records the exact statement vstd proves (and the
one `group_filter_ensures` broadcasts). -/
theorem filter_lemma [Inhabited α] (s : Seq α) (p : α → Prop) :
    (∀ i : Int, 0 ≤ i → i < (s.filter p).len →
      p ((s.filter p).index i)) ∧
    (∀ i : Int, 0 ≤ i → i < s.len → p (s.index i) →
      (s.filter p).contains (s.index i)) ∧
    (s.filter p).len ≤ s.len := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun i low high => filter_pred s p i low high
  · exact fun i low high holds => filter_contains s p i low high holds
  · exact len_filter_le s p

/-- `drop_last` shrinks the length by one (in range). -/
@[simp, grind =] theorem len_dropLast (s : Seq α) (h : 0 < s.len) :
    s.dropLast.len = s.len - 1 := by
  have := len_nonneg s
  simp only [dropLast]
  rw [len_subrange s 0 (s.len - 1) (by omega) (by omega) (by omega)]; omega

/-- `drop_last` strictly shrinks a sequence a `len == 0` guard has ruled
non-empty: the termination goal of `decreases s.len()` recursion through
`s.drop_last()`. -/
@[simp, grind .] theorem len_dropLast_lt (s : Seq α) (h : s.len ≠ 0) :
    s.dropLast.len < s.len := by
  have := len_nonneg s
  rw [len_dropLast s (by omega)]; omega

/-- Indexing `drop_last` below its length reads the base sequence. -/
@[simp, grind =] theorem index_dropLast [Inhabited α] (s : Seq α) (i : Int)
    (low : 0 ≤ i) (high : i < s.len - 1) : s.dropLast.index i = s.index i := by
  simp only [dropLast]
  rw [index_subrange s 0 (s.len - 1) i (by omega) low (by omega)]; simp

/-- Variant of `index_dropLast` with the upper bound stated against `s.dropLast.len`. -/
@[simp, grind =] theorem index_dropLast_of_lt_len [Inhabited α] (s : Seq α) (i : Int)
    (low : 0 ≤ i) (high : i < s.dropLast.len) : s.dropLast.index i = s.index i := by
  have hnn := len_nonneg s
  have hpos : 0 < s.len := by
    by_contra h
    have h0 : s.len = 0 := by omega
    have hdl : s.dropLast.len = 0 := by
      simp only [dropLast, subrange, len] at h0 ⊢
      have : s.length = 0 := by omega
      simp [this]
    omega
  rw [len_dropLast s hpos] at high
  exact index_dropLast s i low high

/-- Dropping the last element of a pushed sequence recovers the original sequence. -/
@[simp, grind =] theorem dropLast_push (s : Seq α) (x : α) :
    (s.push x).dropLast = s := by
  simp only [dropLast, push, subrange, len, List.length_append, List.length_singleton,
    Int.toNat_zero, List.drop_zero]
  have h : (((s.length + 1 : Nat) : Int) - 1 - 0).toNat = s.length := by omega
  rw [h, List.take_left]

/-- The last element of a pushed sequence is the pushed element. -/
@[simp, grind =] theorem last_push [Inhabited α] (s : Seq α) (x : α) :
    (s.push x).last = x := by
  simp only [last, len_push]
  have h : s.len + 1 - 1 = s.len := by omega
  rw [h, index_push_last]

/-- Updating the last element of a nonempty sequence does not change `drop_last`. -/
@[simp, grind =] theorem dropLast_update_last (s : Seq α) (x : α) (h : 0 < s.len) :
    (s.update (s.len - 1) x).dropLast = s.dropLast := by
  have hge : (0 : Int) ≤ s.len - 1 := by omega
  have hlen : 0 < s.length := by simpa [len] using h
  have hupd : s.update (s.len - 1) x = s.set (s.length - 1) x := by
    simp only [update, if_pos hge]
    congr 1
    simp only [len]; omega
  rw [dropLast, dropLast, len_update, hupd, subrange, subrange]
  simp only [len, Int.toNat_zero, List.drop_zero]
  have htake : (((s.length : Int) - 1) - 0).toNat = s.length - 1 := by omega
  rw [htake]
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]
  · intro k hk1 hk2
    simp only [List.length_take, List.length_set] at hk1
    have hlt : k < s.length - 1 := by omega
    rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by omega)]

/-- Updating the last element of a nonempty sequence sets `last` to the new value. -/
@[simp, grind =] theorem last_update_last [Inhabited α] (s : Seq α) (x : α) (h : 0 < s.len) :
    (s.update (s.len - 1) x).last = x := by
  simp only [last, len_update]
  exact index_update_same s (s.len - 1) x (by omega) (by omega)

/-- Updating an element at `k ≥ j` leaves the prefix subrange `[0, j)` unchanged. -/
@[simp, grind =] theorem subrange_zero_update_of_ge (s : Seq α) (j k : Int) (x : α)
    (hj0 : 0 ≤ j) (hjk : j ≤ k) :
    (s.update k x).subrange 0 j = s.subrange 0 j := by
  have hk0 : 0 ≤ k := by omega
  simp only [subrange, update, hk0, if_true, Int.toNat_zero, List.drop_zero]
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]
  · intro m hm1 hm2
    simp only [List.length_take, List.length_set] at hm1
    have hlt : m < (j - 0).toNat := by omega
    rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by omega)]

/-- Dropping the last element of a nonempty subrange `[i, j)` yields `[i, j - 1)`. -/
@[simp, grind =] theorem dropLast_subrange (s : Seq α) (i j : Int)
    (low : 0 ≤ i) (order : i < j) (high : j ≤ s.len) :
    (s.subrange i j).dropLast = s.subrange i (j - 1) := by
  have hl := len_nonneg s
  simp only [dropLast, subrange, len] at high ⊢
  simp only [Int.toNat_zero, List.drop_zero, List.length_take, List.length_drop, List.take_take]
  congr 1
  omega

/-- Dropping the last element of `[i, j + 1)` yields `[i, j)`. -/
@[simp, grind =] theorem dropLast_subrange_succ (s : Seq α) (i j : Int)
    (low : 0 ≤ i) (order : i ≤ j) (high : j < s.len) :
    (s.subrange i (j + 1)).dropLast = s.subrange i j := by
  rw [dropLast_subrange s i (j + 1) low (by omega) (by omega)]
  simp only [Int.add_sub_cancel]

/-- The last element of a nonempty subrange `[i, j)` is `s.index (j - 1)`. -/
@[simp, grind =] theorem last_subrange [Inhabited α] (s : Seq α) (i j : Int)
    (low : 0 ≤ i) (order : i < j) (high : j ≤ s.len) :
    (s.subrange i j).last = s.index (j - 1) := by
  simp only [last]
  rw [len_subrange s i j low (by omega) high]
  rw [index_subrange s i j (j - i - 1) low (by omega) (by omega)]
  congr 1; omega

/-- The last element of `[i, j + 1)` is `s[j]`. -/
@[simp, grind =] theorem last_subrange_succ [Inhabited α] (s : Seq α) (i j : Int)
    (low : 0 ≤ i) (order : i ≤ j) (high : j < s.len) :
    (s.subrange i (j + 1)).last = s.index j := by
  rw [last_subrange s i (j + 1) low (by omega) (by omega)]
  simp only [Int.add_sub_cancel]

/-- vstd's `drop_last_distributes_over_add`: `(a + b).drop_last = a +
b.drop_last` when `b` is nonempty. -/
theorem dropLast_add (a b : Seq α) (h : 0 < b.len) :
    (a.add b).dropLast = a.add b.dropLast := by
  have hb : 0 < b.length := by simpa [len] using h
  simp only [dropLast, add, subrange, len, Int.toNat_zero, List.drop_zero]
  have e1 : (((a ++ b).length : Int) - 1 - 0).toNat = a.length + (b.length - 1) := by
    simp only [List.length_append]; omega
  have e2 : ((b.length : Int) - 1 - 0).toNat = b.length - 1 := by omega
  rw [e1, e2, List.take_append]
  have ht : List.take (a.length + (b.length - 1)) a = a :=
    List.take_of_length_le (by omega)
  have he : a.length + (b.length - 1) - a.length = b.length - 1 := by omega
  rw [ht, he]

/-- `remove` at an in-range index shrinks the length by one. -/
@[simp] theorem len_remove (s : Seq α) (i : Int)
    (low : 0 ≤ i) (high : i < s.len) : (s.remove i).len = s.len - 1 := by
  have := len_nonneg s
  simp only [remove]
  rw [len_add, len_subrange s 0 i (by omega) low (by omega),
    len_subrange s (i + 1) s.len (by omega) (by omega) (by omega)]
  omega

/-- vstd's `insert_ensures`, length part: in range, `insert` grows the
sequence by one. -/
@[simp, grind =] theorem len_insert (s : Seq α) (i : Int) (a : α)
    (low : 0 ≤ i) (high : i ≤ s.len) : (s.insert i a).len = s.len + 1 := by
  have := len_nonneg s
  simp only [insert]
  rw [len_add, len_push, len_subrange s 0 i (by omega) low high,
    len_subrange s i s.len low high (by omega)]
  omega

/-- vstd's `insert_ensures`, element part: below `i` unchanged, `i` the new
element, above `i` shifted by one. -/
@[grind =] theorem index_insert [Inhabited α] (s : Seq α) (i : Int) (a : α) (k : Int)
    (low : 0 ≤ i) (high : i ≤ s.len) (k0 : 0 ≤ k) (k1 : k ≤ s.len) :
    (s.insert i a).index k =
      if k < i then s.index k else if k = i then a else s.index (k - 1) := by
  have hl := len_nonneg s
  have hp : ((s.subrange 0 i).push a).len = i + 1 := by
    rw [len_push, len_subrange s 0 i (by omega) low high]; omega
  have hsub : (s.subrange 0 i).len = i := by
    rw [len_subrange s 0 i (by omega) low high]; omega
  simp only [insert]
  by_cases hk : k ≤ i
  · rw [index_add_left _ _ k k0 (by rw [hp]; omega)]
    by_cases hki : k < i
    · rw [if_pos hki, index_push_prefix _ _ k k0 (by rw [hsub]; exact hki),
        index_subrange s 0 i k (by omega) k0 (by omega)]
      simp
    · have hke : k = i := by omega
      subst hke
      rw [if_neg hki, if_pos rfl]
      have := index_push_last (s.subrange 0 k) a
      rw [hsub] at this
      exact this
  · rw [if_neg (by omega), if_neg (by omega), index_add_right _ _ k (by rw [hp]; omega), hp,
      index_subrange s i s.len (k - (i + 1)) low (by omega) (by omega)]
    congr 1; omega

/-- `dropLast` preserves any elementwise predicate unconditionally. -/
theorem forall_index_dropLast [Inhabited α] {s : Seq α} {P : α → Prop}
    (h : ∀ i : Int, (0 ≤ i ∧ i < s.len) → P (s.index i)) :
    ∀ i : Int, (0 ≤ i ∧ i < s.dropLast.len) → P (s.dropLast.index i) :=
  forall_index_subrange h 0 (s.len - 1)

/-- `dropFirst` preserves any elementwise predicate unconditionally. -/
theorem forall_index_dropFirst [Inhabited α] {s : Seq α} {P : α → Prop}
    (h : ∀ i : Int, (0 ≤ i ∧ i < s.len) → P (s.index i)) :
    ∀ i : Int, (0 ≤ i ∧ i < s.dropFirst.len) → P (s.dropFirst.index i) :=
  forall_index_subrange h 1 s.len

/-- `remove` preserves any elementwise predicate unconditionally. -/
theorem forall_index_remove [Inhabited α] {s : Seq α} {P : α → Prop}
    (h : ∀ i : Int, (0 ≤ i ∧ i < s.len) → P (s.index i)) (k : Int) :
    ∀ i : Int, (0 ≤ i ∧ i < (s.remove k).len) → P ((s.remove k).index i) :=
  forall_index_add (forall_index_subrange h 0 k) (forall_index_subrange h (k + 1) s.len)

/-- `insert` preserves any elementwise predicate unconditionally when `P a`. -/
theorem forall_index_insert [Inhabited α] {s : Seq α} {a : α} {P : α → Prop}
    (h : ∀ i : Int, (0 ≤ i ∧ i < s.len) → P (s.index i)) (ha : P a) (k : Int) :
    ∀ i : Int, (0 ≤ i ∧ i < (s.insert k a).len) → P ((s.insert k a).index i) :=
  forall_index_add (forall_index_push (forall_index_subrange h 0 k) ha)
    (forall_index_subrange h k s.len)

/-- `filter` preserves any elementwise predicate unconditionally. -/
theorem forall_index_filter [Inhabited α] {s : Seq α} {q P : α → Prop}
    (h : ∀ i : Int, (0 ≤ i ∧ i < s.len) → P (s.index i)) :
    ∀ i : Int, (0 ≤ i ∧ i < (s.filter q).len) → P ((s.filter q).index i) := by
  rw [forall_index_iff_forall_mem] at h ⊢
  intro x hx
  exact h x ((mem_filter s q x).mp hx).1

end Seq

/-! ### Sequence → multiset bridge (vstd `Seq::to_multiset`)

Verus keeps `to_multiset` CLOSED and exposes its behaviour through the
`to_multiset_ensures` broadcast lemmas. Here it is definitionally the
underlying `List` coerced to Mathlib's `Multiset`, so that lemma surface is
library-fact territory (proved, kernel-checked) instead of an
axiomatization. -/

namespace Seq

/-- vstd `Seq::to_multiset`: the multiset of a sequence's elements, order
forgotten. -/
def toMultiset (s : Seq α) : Vermilion.Multiset α := (s : _root_.Multiset α)

@[simp] theorem toMultiset_empty : (empty : Seq α).toMultiset = Multiset.empty :=
  rfl

/-- `to_multiset` turns concatenation into multiset sum (the fact
`mergesort.rs` proves by hand as `lemma_to_multiset_distributes_over_add`). -/
@[simp, grind =] theorem toMultiset_add (s1 s2 : Seq α) :
    (s1.add s2).toMultiset = s1.toMultiset + s2.toMultiset := by
  simp [toMultiset, add]

/-- `to_multiset` turns `push` into multiset insertion (vstd's
`to_multiset_build`). -/
@[simp, grind =] theorem toMultiset_push (s : Seq α) (x : α) :
    (s.push x).toMultiset = s.toMultiset.insert x := by
  simp only [toMultiset, push, Multiset.insert, Multiset.cons_coe]
  exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton x s)

/-- `to_multiset` preserves length (vstd's `to_multiset_len`). -/
@[simp] theorem toMultiset_len (s : Seq α) : s.toMultiset.len = s.len := by
  simp [toMultiset, Multiset.len, len]

/-- `to_multiset` reflects membership (vstd's `to_multiset_contains`):
`s.contains a ↔ s.to_multiset().count(a) > 0`. -/
theorem toMultiset_contains [Inhabited α] [DecidableEq α] (s : Seq α) (a : α) :
    s.contains a ↔ 0 < s.toMultiset.count a := by
  have hcount : 0 < s.toMultiset.count a ↔ a ∈ (s : List α) := by
    rw [toMultiset, Multiset.count, _root_.Multiset.coe_count]
    constructor
    · intro h; exact List.count_pos_iff.mp (by exact_mod_cast h)
    · intro h; exact_mod_cast List.count_pos_iff.mpr h
  rw [hcount, contains]
  constructor
  · rintro ⟨i, ⟨hi0, hilt⟩, rfl⟩
    have hb : i.toNat < s.length := by simp only [len] at hilt; omega
    simp only [index, if_pos hi0, List.getD_eq_getElem s default hb]
    exact List.getElem_mem hb
  · intro h
    obtain ⟨n, hn, hval⟩ := List.mem_iff_getElem.mp h
    refine ⟨(n : Int), ⟨Int.natCast_nonneg n, ?_⟩, ?_⟩
    · simp only [len]; exact_mod_cast hn
    · simp only [index, if_pos (Int.natCast_nonneg n), Int.toNat_natCast,
        List.getD_eq_getElem s default hn]; exact hval

end Seq
end Vermilion
