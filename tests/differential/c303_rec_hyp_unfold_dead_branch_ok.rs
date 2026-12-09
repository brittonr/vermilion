// expect: pass
// Unfolding a recursive `spec fn` in hypotheses (`vrml_unfold_rec_hyps`) to
// refute an impossible overflow branch (`exfalso; vrml_fast_omega`) when the
// goal itself mentions no recursive `spec fn`.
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

proof fn lemma_step_no_overflow(s: Seq<Span>, idx: int, total: u64)
    requires
        0 <= idx < s.len(),
        s[idx].lo < s[idx].hi,
        total as int == sum_spans(s.subrange(0, idx)),
        sum_spans(s.subrange(0, idx + 1)) <= u64::MAX as int,
    ensures
        (s[idx].hi - s[idx].lo) <= u64::MAX - total,
{
    assert(s.subrange(0, idx + 1).drop_last() == s.subrange(0, idx));
    assert(s.subrange(0, idx + 1).last() == s[idx]);
}

} // verus!
