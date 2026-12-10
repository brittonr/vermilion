// expect: pass
// Positive parity test for demand-driven selective spec unfolding in `vrml_norm`:
// - Unrelated visible module specs (and heavy hypothesis invariants) must not
//   blow up obligations that close folded (Stage 0) or by goal-only unfolding
//   (Stage 1),
// - Multi-hop transitive visible spec chains (`top_spec -> mid_spec -> leaf_spec`)
//   must still unfold on demand (both in goal and in hypotheses, Stage 1 & 2).
use vstd::prelude::*;
verus! {

pub open spec fn leaf_offset(x: int) -> int {
    x + 4096
}

pub open spec fn mid_aligned(x: int) -> bool {
    leaf_offset(x) % 4096 == 0
}

pub open spec fn top_valid_addr(x: int) -> bool {
    0 <= x && x < 0x1000_0000 && mid_aligned(x)
}

pub open spec fn unrelated_heavy_a(s: Seq<u8>) -> bool {
    s.len() >= 64 && forall|i: int| 0 <= i < s.len() ==> (s[i] as int) < 256
}

pub open spec fn unrelated_heavy_b(s: Seq<u8>, k: int) -> bool {
    unrelated_heavy_a(s) && 0 <= k < s.len() && (s[k] as int) >= 0
}

pub open spec fn unrelated_heavy_c(s: Seq<u8>, a: int, b: int) -> bool {
    unrelated_heavy_b(s, a) && unrelated_heavy_b(s, b) && a <= b
}

pub fn check_stage0_and_stage1(s: &[u8], x: u64) -> (res: Result<u64, u64>)
    requires
        unrelated_heavy_c(s@, 0, 1),
        x < 0x1000_0000u64,
        x % 4096u64 == 0u64,
    ensures
        res is Ok ==> top_valid_addr(res.unwrap() as int),
{
    if s.len() < 64 {
        return Err(1u64);
    }
    Ok(x)
}

pub fn check_stage2_hyp_chain(s: &[u8], x: u64) -> (out: u64)
    requires
        unrelated_heavy_c(s@, 0, 1),
        top_valid_addr(x as int),
    ensures
        (out as int) == (x as int) + 4096,
        (out as int) % 4096 == 0,
{
    x + 4096u64
}

} // verus!
