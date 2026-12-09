// expect: pass
// Recursive monotonicity over a quantified sorted `Seq<u64>` invariant
// (`vrml_quant_saturate` with `Int.sub_add_cancel` and `by_cases` equality split).
use vstd::prelude::*;
verus! {

spec fn is_sorted(s: Seq<u64>) -> bool {
    forall|k: int| 0 <= k && k + 1 < s.len() ==> #[trigger] s[k] <= s[k + 1]
}

proof fn lemma_sorted_mono(s: Seq<u64>, i: int, j: int)
    requires
        is_sorted(s),
        0 <= i <= j < s.len(),
    ensures
        s[i] <= s[j],
    decreases j - i,
{
    if i < j {
        lemma_sorted_mono(s, i, j - 1);
        assert(s[j - 1] <= s[j]);
    }
}

} // verus!
