// expect: fail @ 37
// Fail-closed negative control paired with c317: claiming an illegal phase
// transition (Init -> Frozen skipping Staged) succeeds must be rejected.
use vstd::prelude::*;
verus! {

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Phase {
    Init,
    Staged,
    Frozen,
    Transferred,
    Retired,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum StepErr {
    BadLen,
    BadBudget,
    BadPhase,
    Forbidden,
    Overflow,
}

pub open spec fn spec_step_ok(from: Phase, to: Phase) -> bool {
    match (from, to) {
        (Phase::Init, Phase::Staged) => true,
        (Phase::Staged, Phase::Frozen) => true,
        (Phase::Frozen, Phase::Transferred) => true,
        (Phase::Transferred, Phase::Retired) => true,
        _ => false,
    }
}

pub fn transition_wrong(from: Phase, to: Phase) -> (res: Result<Phase, StepErr>)
    ensures
        res.is_ok() <==> (spec_step_ok(from, to) || (from == Phase::Init && to == Phase::Frozen)),
{
    match (from, to) {
        (Phase::Init, Phase::Staged)
        | (Phase::Staged, Phase::Frozen)
        | (Phase::Frozen, Phase::Transferred)
        | (Phase::Transferred, Phase::Retired) => Ok(to),
        _ => Err(StepErr::BadPhase),
    }
}

} // verus!
