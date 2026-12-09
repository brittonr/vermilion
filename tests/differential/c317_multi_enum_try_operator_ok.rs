// expect: pass
// Positive parity test for generalized `vrml_datatype_cases`:
// multi-variant nullary enum (5 variants) transition + Rust `?` propagation
// over a 5-variant error enum.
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

pub fn transition(from: Phase, to: Phase) -> (res: Result<Phase, StepErr>)
    ensures
        res.is_ok() <==> spec_step_ok(from, to),
        match res {
            Ok(next) => next == to && spec_step_ok(from, to),
            Err(_) => !spec_step_ok(from, to),
        },
{
    match (from, to) {
        (Phase::Init, Phase::Staged)
        | (Phase::Staged, Phase::Frozen)
        | (Phase::Frozen, Phase::Transferred)
        | (Phase::Transferred, Phase::Retired) => Ok(to),
        _ => Err(StepErr::BadPhase),
    }
}

pub fn check_budget(b: u32) -> (res: Result<(), StepErr>)
    ensures
        res.is_ok() <==> (0 < b && b <= 1024),
{
    if b == 0 || b > 1024 {
        return Err(StepErr::BadBudget);
    }
    Ok(())
}

pub fn guarded_transition(b: u32, from: Phase, to: Phase) -> (res: Result<Phase, StepErr>)
    ensures
        res.is_ok() <==> (0 < b && b <= 1024 && spec_step_ok(from, to)),
{
    check_budget(b)?;
    transition(from, to)
}

} // verus!
