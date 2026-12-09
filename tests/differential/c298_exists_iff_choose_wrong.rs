// expect: fail @ 21
// Fail-closed negative guard for point-set `Iff` + `choose` witness equivalence:
// `s.subrange(0, s.len() - 1)` drops the last interval so `point_in_any` is not equivalent.
use vstd::prelude::*;
verus! {

pub struct Interval {
    pub lo: u64,
    pub hi: u64,
}

spec fn point_in_any(x: u64, s: Seq<Interval>) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).lo <= x && x < s[i].hi
}

proof fn lemma_subrange_truncated_wrong(s: Seq<Interval>, n: int)
    requires
        s.len() > 0,
        n == s.len() - 1,
    ensures
        forall|x: u64| point_in_any(x, s.subrange(0, n)) <==> point_in_any(x, s),
{
}

} // verus!
