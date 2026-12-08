// expect: pass
// Unbounded-length slice loop (`&[u8]` without an explicit `s@.len() <= K`):
// exercises `Primitive::Slice`'s physical `usize` length type fact so `i += 1`
// never overflows `usize` when `i < s.len()`.
use vstd::prelude::*;
verus! {
fn count_zeros(s: &[u8]) -> (n: usize)
    ensures
        n <= s@.len(),
{
    let mut i: usize = 0;
    let mut zeros: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            zeros <= i,
        decreases s@.len() - i,
    {
        if s[i] == 0 {
            zeros += 1;
        }
        i += 1;
    }
    zeros
}
} // verus!
