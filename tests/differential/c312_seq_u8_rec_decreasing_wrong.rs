// expect: fail @ 38
// Fail-closed negative control paired with c311: wrong postcondition on a
// recursive spec reading Seq<u8> elements must be rejected by both Verus and Lean.
use vstd::prelude::*;
verus! {

pub open spec fn spec_align4(n: int) -> int {
    ((n + 3) / 4) * 4
}

pub open spec fn spec_u16_le(buf: Seq<u8>, off: int) -> int {
    (buf[off] as int) + (buf[off + 1] as int) * 256
}

pub open spec fn spec_count_records(buf: Seq<u8>, pos: int, end: int) -> nat
    decreases if pos <= end { end - pos } else { 0 },
{
    if pos < 0 || end > buf.len() || pos >= end {
        0nat
    } else if end - pos < 4 {
        0nat
    } else {
        let len = spec_u16_le(buf, pos);
        let step = 4 + spec_align4(len);
        if step > end - pos {
            0nat
        } else {
            1nat + spec_count_records(buf, pos + step, end)
        }
    }
}

pub proof fn lemma_short_tail_records_wrong(buf: Seq<u8>, pos: int, end: int)
    requires
        0 <= pos <= end <= buf.len(),
        end - pos < 4,
    ensures
        spec_count_records(buf, pos, end) == 1nat,
{
}

} // verus!
