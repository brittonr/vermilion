// expect: fail @ 75
use vstd::prelude::*;
verus! {

use core::cmp::Ordering;

// The explicit `Seq` of c264, repeated so the wrong claim below is
// attributable to the specification and not to a missing one.
pub struct Seq(pub i64);

impl vstd::std_specs::cmp::PartialEqSpecImpl for Seq {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Seq) -> bool { self.0 == other.0 }
}

impl PartialEq for Seq {
    fn eq(&self, other: &Seq) -> (r: bool) { self.0 == other.0 }
}

impl Eq for Seq {}

impl vstd::std_specs::cmp::PartialOrdSpecImpl for Seq {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Seq) -> Option<Ordering> {
        if self.0 < other.0 {
            Some(Ordering::Less)
        } else if self.0 > other.0 {
            Some(Ordering::Greater)
        } else {
            Some(Ordering::Equal)
        }
    }
}

impl PartialOrd for Seq {
    fn partial_cmp(&self, other: &Seq) -> (r: Option<Ordering>) {
        if self.0 < other.0 {
            Some(Ordering::Less)
        } else if self.0 > other.0 {
            Some(Ordering::Greater)
        } else {
            Some(Ordering::Equal)
        }
    }
}

impl vstd::std_specs::cmp::OrdSpecImpl for Seq {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Seq) -> Ordering {
        if self.0 < other.0 {
            Ordering::Less
        } else if self.0 > other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

impl Ord for Seq {
    fn cmp(&self, other: &Seq) -> (r: Ordering) {
        if self.0 < other.0 {
            Ordering::Less
        } else if self.0 > other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

// `>` is the provided `gt`, whose spec says Greater; at equal fields the
// claim about `>=` is false, so this must fail on both sides.
fn at_least(a: Seq, b: Seq) -> (r: bool)
    ensures r == (a.0 >= b.0),
{
    a > b
}
}
