// expect: fail @ 16
// Fail-closed negative guard for quantified sorted `Seq`:
// non-strict `s[k] <= s[k + 1]` does not imply strict `s[i] < s[j]` even when `i < j`.
use vstd::prelude::*;
verus! {

spec fn is_sorted(s: Seq<u64>) -> bool {
    forall|k: int| 0 <= k && k + 1 < s.len() ==> #[trigger] s[k] <= s[k + 1]
}

proof fn lemma_sorted_strict_wrong(s: Seq<u64>, i: int, j: int)
    requires
        is_sorted(s),
        0 <= i < j < s.len(),
    ensures
        s[i] < s[j],
{
}

} // verus!
