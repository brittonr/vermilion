// expect: pass
// Regression pair for two Specs.lean elaboration fixes:
// 1. Computable `Decidable (inUnsignedRange bits x)` / `inSignedRange` in
//    `Vermilion.Prelude` so recursive `spec fn`s taking fixed-width integer
//    parameters (e.g. `u16`) type-check `if inUnsignedRange 16 target then ...`
//    without `synthInstanceFailed`.
// 2. `Expr.needsClassical` recursing into `lhs` of `.binary .emod lhs (.int v)`
//    and `.binary .ediv lhs (.int v)` in `Vermilion.Ir.Print` so `const`
//    expressions containing nested `ediv` inside an integer-range `emod` are
//    marked `noncomputable` instead of failing with `dependsOnNoncomputable`.
use vstd::prelude::*;
verus! {

pub const BLOCK_SIZE: u64 = 4096;
pub const MAX_ALIGNED_BYTES: u64 = (u64::MAX / BLOCK_SIZE) * BLOCK_SIZE;

pub open spec fn count_matching(xs: Seq<u16>, target: u16) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0nat
    } else {
        count_matching(xs.drop_last(), target)
            + if xs.last() == target { 1nat } else { 0nat }
    }
}

pub fn check_aligned_limit(n: u64, tag: u16) -> (res: bool)
    ensures
        res <==> n <= MAX_ALIGNED_BYTES && tag < 100u16,
{
    n <= MAX_ALIGNED_BYTES && tag < 100u16
}

pub proof fn lemma_count_empty(target: u16)
    ensures
        count_matching(Seq::<u16>::empty(), target) == 0nat,
{
}

} // verus!
