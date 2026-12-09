// expect: fail @ 29
// Fail-closed negative control for hypothesis recursive-spec unfolding:
// dropping the `sum_spans(s.subrange(0, idx + 1)) <= u64::MAX` precondition
// leaves overflow possible when `total + (hi - lo) > u64::MAX`.
use vstd::prelude::*;
verus! {

pub struct Span {
    pub lo: u64,
    pub hi: u64,
}

spec fn sum_spans(s: Seq<Span>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sum_spans(s.drop_last()) + (s.last().hi - s.last().lo)
    }
}

proof fn lemma_step_no_overflow_wrong(s: Seq<Span>, idx: int, total: u64)
    requires
        0 <= idx < s.len(),
        s[idx].lo < s[idx].hi,
        total as int == sum_spans(s.subrange(0, idx)),
    ensures
        (s[idx].hi - s[idx].lo) <= u64::MAX - total,
{
    assert(s.subrange(0, idx + 1).drop_last() == s.subrange(0, idx));
    assert(s.subrange(0, idx + 1).last() == s[idx]);
}

} // verus!
