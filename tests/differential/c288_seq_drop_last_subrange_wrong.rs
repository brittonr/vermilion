// expect: fail @ 11
// Fail-closed negative guard for prefix-subrange `last`:
// `s.subrange(0, idx + 1).last()` is `s[idx]`, not `s[idx - 1]`.
use vstd::prelude::*;
verus! {

proof fn lemma_seq_subrange_last_wrong(s: Seq<u64>, idx: int)
    requires
        1 <= idx < s.len(),
    ensures
        s.subrange(0, idx + 1).last() == s[idx - 1],
{
}

} // verus!
