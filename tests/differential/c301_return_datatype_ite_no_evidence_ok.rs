// expect: pass
// Return-position datatype `if/else` (`Result<bool, Err>`): lowering via a
// fresh join binder + `Statement::Branch` avoids embedding `Expr::Ite` over a
// `Prop` condition inside `ensures` (zero `Evidence.lean` / `Decidable` needed,
// closes issue #48).
use vstd::prelude::*;
verus! {

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CheckErr {
    Overlap,
}

pub fn ensure_disjoint_flag(a_hi: u64, b_lo: u64) -> (res: Result<bool, CheckErr>)
    ensures
        res is Ok <==> a_hi <= b_lo,
        res is Ok ==> res->Ok_0 == true,
{
    let ok = a_hi <= b_lo;
    if ok {
        Ok(true)
    } else {
        Err(CheckErr::Overlap)
    }
}

} // verus!
