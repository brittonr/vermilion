// expect: pass
// Unsigned bitwise complement (`!x`) lowers to `(bitop xor u W x (2^W - 1))`
// over `Vermilion.Bits` (`BitVec W`). Verifies both concrete complement
// arithmetic and bit-clearing identities (`(a & !b) & b == 0`).
use vstd::prelude::*;
verus! {
fn clear_mask_u32(a: u32, m: u32) -> (r: u32)
    ensures
        (r & m) == 0u32,
{
    let r = a & !m;
    assert(((a & !m) & m) == 0u32) by (bit_vector);
    r
}

proof fn lemma_bitnot_u32_identities(x: u32, a: u32, m: u32)
    ensures
        (x & !x) == 0u32,
        ((a & !m) & m) == 0u32,
        ((a & !(a & m)) & m) == 0u32,
        (!0u32) == 0xffff_ffffu32,
        (!0xffff_ffffu32) == 0u32,
{
    assert((x & !x) == 0u32) by (bit_vector);
    assert(((a & !m) & m) == 0u32) by (bit_vector);
    assert(((a & !(a & m)) & m) == 0u32) by (bit_vector);
    assert((!0u32) == 0xffff_ffffu32) by (bit_vector);
    assert((!0xffff_ffffu32) == 0u32) by (bit_vector);
}

fn bitnot_u8_exact(x: u8) -> (r: u8)
    ensures
        r as int == 255 - (x as int),
{
    let r = !x;
    assert((!x) == sub(255u8, x)) by (bit_vector);
    r
}
} // verus!
