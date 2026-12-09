// expect: fail @ 32
// Fail-closed negative guard for recursive `spec fn` over a 1-constructor struct `Seq`:
// claiming `sum_lens(s) <= s.last().lo` fails when `s = [[0, 10]]` (`sum_lens = 10 > 0`).
use vstd::prelude::*;
verus! {

pub struct Interval {
    pub lo: u64,
    pub hi: u64,
}

spec fn is_canonical(s: Seq<Interval>) -> bool {
    (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).lo < s[i].hi)
    && (forall|i: int, j: int|
        0 <= i < j < s.len() ==> (#[trigger] s[i]).hi < (#[trigger] s[j]).lo)
}

spec fn sum_lens(s: Seq<Interval>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sum_lens(s.drop_last()) + (s.last().hi - s.last().lo)
    }
}

proof fn lemma_sum_bounded_wrong(s: Seq<Interval>)
    requires
        is_canonical(s),
    ensures
        s.len() > 0 ==> sum_lens(s) <= s.last().lo,
    decreases s.len(),
{
    if s.len() == 1 {
        assert(s.drop_last().len() == 0);
        assert(sum_lens(s.drop_last()) == 0);
        assert(s.last() == s[0]);
    }
}

} // verus!
