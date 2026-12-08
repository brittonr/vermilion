// expect: fail @ 17
// Fail-closed negative guard for slice loop bounds: indexing `s[i + 1]` when
// only `i < s.len()` is known can go out of bounds (`i + 1 == s.len()`).
use vstd::prelude::*;
verus! {
fn bad_slice_loop_oob(s: &[u8]) -> (acc: u8)
{
    let mut i: usize = 0;
    let mut acc: u8 = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
        decreases s@.len() - i,
    {
        acc = s[i + 1];
        i += 1;
    }
    acc
}
} // verus!
