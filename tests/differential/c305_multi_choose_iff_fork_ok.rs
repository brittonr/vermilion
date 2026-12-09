// expect: pass
// Multi-`choose` + complementary `if/else` fork `point_in_any` `Iff` transfer
// across an extended subrange (`qsTryExistsForkFastPath`, `qsRewriteChooseSpecEqs`,
// 2-pass `qsSimpSeq`, and `fastOmegaCloseGoal` with `chooseSpec` generalization).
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

proof fn lemma_append_equiv(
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
        next_s[pw + 1] == orig[ri],
    ensures
        forall|x: u64|
            #[trigger] point_in_any(x, orig.subrange(0, ri + 1))
                <==> point_in_any(x, next_s.subrange(0, pw + 2)),
{
    let prev_out = prev.subrange(0, pw + 1);
    let new_out = next_s.subrange(0, pw + 2);
    let old_prev = orig.subrange(0, ri);
    let old_next = orig.subrange(0, ri + 1);
    assert forall|x: u64|
        #[trigger] point_in_any(x, old_next) <==> point_in_any(x, new_out)
    by {
        if point_in_any(x, old_next) {
            let k = choose|k: int| 0 <= k < old_next.len() && #[trigger] point_in_span(x, old_next[k]);
            if k < ri {
                assert(old_prev[k] == old_next[k]);
                assert(point_in_span(x, old_prev[k]));
                assert(point_in_any(x, old_prev));
                assert(point_in_any(x, prev_out));
                let j = choose|j: int| 0 <= j < prev_out.len() && #[trigger] point_in_span(x, prev_out[j]);
                assert(new_out[j] == prev_out[j]);
                assert(point_in_span(x, new_out[j]));
            } else {
                assert(old_next[k] == orig[ri]);
                assert(point_in_span(x, new_out[pw + 1]));
            }
        }
        if point_in_any(x, new_out) {
            let j = choose|j: int| 0 <= j < new_out.len() && #[trigger] point_in_span(x, new_out[j]);
            if j <= pw {
                assert(prev_out[j] == new_out[j]);
                assert(point_in_span(x, prev_out[j]));
                assert(point_in_any(x, prev_out));
                assert(point_in_any(x, old_prev));
                let k = choose|k: int| 0 <= k < old_prev.len() && #[trigger] point_in_span(x, old_prev[k]);
                assert(old_next[k] == old_prev[k]);
                assert(point_in_span(x, old_next[k]));
            } else {
                assert(old_next[ri] == orig[ri]);
                assert(point_in_span(x, old_next[ri]));
            }
        }
    };
}

} // verus!
