// expect: pass
// Positive parity test for Seq<u8> element-range invariants + recursive spec
// termination (`vrml_decreasing_seq`) reading multi-byte lengths through
// non-recursive helper specs (modeled on ELF PT_NOTE stream parsing).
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

pub proof fn lemma_empty_records(buf: Seq<u8>, pos: int)
    requires
        0 <= pos <= buf.len(),
    ensures
        spec_count_records(buf, pos, pos) == 0nat,
{
}

pub proof fn lemma_short_tail_records(buf: Seq<u8>, pos: int, end: int)
    requires
        0 <= pos <= end <= buf.len(),
        end - pos < 4,
    ensures
        spec_count_records(buf, pos, end) == 0nat,
{
}

} // verus!
