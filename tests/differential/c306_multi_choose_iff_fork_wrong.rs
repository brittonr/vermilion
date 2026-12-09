// expect: fail @ 36
// Fail-closed negative control for multi-`choose` + complementary fork `Iff`:
// omitting `next_s[pw + 1] == orig[ri]` leaves the newly appended element unconstrained.
use vstd::prelude::*;
verus! {

pub struct Span {
    pub lo: u64,
    pub hi: u64,
}

spec fn point_in_span(x: u64, sp: Span) -> bool {
    sp.lo <= x && x < sp.hi
}

spec fn point_in_any(x: u64, s: Seq<Span>) -> bool {
    exists|i: int| 0 <= i < s.len() && point_in_span(x, #[trigger] s[i])
}

proof fn lemma_append_equiv_wrong(
    orig: Seq<Span>,
    prev: Seq<Span>,
    next_s: Seq<Span>,
    pw: int,
    ri: int,
)
    requires
        orig.len() == prev.len(),
        orig.len() == next_s.len(),
        0 <= pw < ri < orig.len(),
        forall|x: u64|
            #[trigger] point_in_any(x, orig.subrange(0, ri))
                <==> point_in_any(x, prev.subrange(0, pw + 1)),
        forall|k: int| 0 <= k < next_s.len() && k != pw + 1 ==> next_s[k] == prev[k],
    ensures
        forall|x: u64|
            #[trigger] point_in_any(x, orig.subrange(0, ri + 1))
                <==> point_in_any(x, next_s.subrange(0, pw + 2)),
{
}

} // verus!
