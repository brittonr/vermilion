// expect: fail @ 32
// Fail-closed negative control for adjacent `j < pw + 2` step preservation:
// weakening `prev[pw].hi < extra.lo` to `prev[pw].hi <= extra.lo` breaks strict separation.
use vstd::prelude::*;
verus! {

pub struct Span {
    pub lo: u64,
    pub hi: u64,
}

spec fn adj_separated(s: Seq<Span>) -> bool {
    forall|i: int, j: int|
        0 <= i && j == i + 1 && j < s.len() ==> (#[trigger] s[i]).hi < (#[trigger] s[j]).lo
}

proof fn lemma_extend_adj_separated_wrong(
    prev: Seq<Span>,
    next_s: Seq<Span>,
    pw: int,
    extra: Span,
)
    requires
        0 <= pw,
        pw + 2 <= prev.len(),
        prev.len() == next_s.len(),
        adj_separated(prev.subrange(0, pw + 1)),
        prev[pw].hi <= extra.lo,
        forall|k: int| 0 <= k < next_s.len() && k != pw + 1 ==> next_s[k] == prev[k],
        next_s[pw + 1] == extra,
    ensures
        adj_separated(next_s.subrange(0, pw + 2)),
{
}

} // verus!
