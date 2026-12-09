// expect: pass
// Adjacent `j < pw + 2` (`j = i + 1`) loop-step preservation (`qsTryLoopStepFastPath`
// with `liveBound` + `add_one_add_one` + dedicated `brQ2Budget`) and nested
// `Vermilion.emod a b % 2^64` collapse (`vrml_emod_mod_of_le`).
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

proof fn lemma_extend_adj_separated(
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
        prev[pw].hi < extra.lo,
        forall|k: int| 0 <= k < next_s.len() && k != pw + 1 ==> next_s[k] == prev[k],
        next_s[pw + 1] == extra,
    ensures
        adj_separated(next_s.subrange(0, pw + 2)),
{
    let new_out = next_s.subrange(0, pw + 2);
    let prev_out = prev.subrange(0, pw + 1);
    assert forall|i: int, j: int|
        0 <= i && j == i + 1 && j < new_out.len()
        implies (#[trigger] new_out[i]).hi < (#[trigger] new_out[j]).lo
    by {
        if j <= pw {
            assert(new_out[i] == prev_out[i]);
            assert(new_out[j] == prev_out[j]);
        } else {
            assert(new_out[i] == prev_out[pw]);
            assert(new_out[j] == extra);
        }
    };
}

pub fn check_aligned_nonzero(ptr: u64, align: u64) -> (res: Result<u64, u64>)
    requires
        align >= 1,
    ensures
        res is Ok <==> (ptr > 0 && ptr % align == 0),
        res is Ok ==> res.unwrap() == ptr,
{
    if ptr == 0 {
        return Err(1);
    }
    if ptr % align != 0 {
        return Err(2);
    }
    Ok(ptr)
}

} // verus!
