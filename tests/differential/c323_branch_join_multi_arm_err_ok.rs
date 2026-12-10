// expect: pass
// Positive parity test for Wave 3 pure-Lean rules:
// 1. Generalized multi-arm `match res { Ok(StepOut::Hit(v)) => ..., Ok(StepOut::Miss) => ..., Err(_) => true }`
//    vacuous `Err` early-return discharge via `?` (`tryCloseVacuousErrReturn`).
// 2. Branch-join struct-field counter preservation (`tryBranchJoinClose` +
//    synchronized struct projection reduction) inside a loop with `?` early return.
use vstd::prelude::*;
verus! {

#[derive(Copy, Clone)]
pub enum WalkErr {
    Overflow,
    BadEntry,
}

#[derive(Copy, Clone)]
pub enum StepOut {
    Hit(u64),
    Miss,
}

#[derive(Copy, Clone)]
pub struct WalkStats {
    pub visited: usize,
    pub leaves: usize,
    pub max_leaves: usize,
}

pub open spec fn spec_stats_valid(st: WalkStats) -> bool {
    st.leaves <= st.max_leaves && st.leaves <= st.visited
}

pub fn check_nonzero(x: u64) -> (res: Result<u64, WalkErr>)
    ensures
        match res {
            Ok(v) => v == x && x != u64::MAX,
            Err(_) => true,
        },
{
    if x == u64::MAX {
        return Err(WalkErr::BadEntry);
    }
    Ok(x)
}

pub fn probe_entry(x: u64) -> (res: Result<StepOut, WalkErr>)
    ensures
        match res {
            Ok(StepOut::Hit(v)) => v == x && x != 0 && x != u64::MAX,
            Ok(StepOut::Miss) => x == 0,
            Err(_) => true,
        },
{
    let v = check_nonzero(x)?;
    if v == 0 {
        return Ok(StepOut::Miss);
    }
    Ok(StepOut::Hit(v))
}

pub fn step_and_count(entries: &[u64], limit: usize) -> (res: Result<WalkStats, WalkErr>)
    requires
        limit <= entries@.len(),
        limit < usize::MAX,
    ensures
        match res {
            Ok(st) => spec_stats_valid(st) && st.visited == limit,
            Err(_) => true,
        },
{
    let mut stats = WalkStats { visited: 0, leaves: 0, max_leaves: limit };
    let mut i: usize = 0;
    while i < limit
        invariant
            limit <= entries@.len(),
            limit < usize::MAX,
            0 <= i <= limit,
            stats.visited == i,
            stats.max_leaves == limit,
            stats.leaves <= stats.visited,
            stats.leaves <= stats.max_leaves,
        decreases limit - i,
    {
        let v = check_nonzero(entries[i])?;
        if v != 0 {
            if stats.leaves == stats.max_leaves {
                return Err(WalkErr::Overflow);
            }
            stats = WalkStats {
                visited: stats.visited + 1,
                leaves: stats.leaves + 1,
                max_leaves: stats.max_leaves,
            };
        } else {
            stats = WalkStats {
                visited: stats.visited + 1,
                leaves: stats.leaves,
                max_leaves: stats.max_leaves,
            };
        }
        i = i + 1;
    }
    Ok(stats)
}

} // verus!
