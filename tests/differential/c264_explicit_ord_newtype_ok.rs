// expect: pass
use vstd::prelude::*;
verus! {

use core::cmp::Ordering;

// An EXPLICITLY specified newtype: the ordering is the field's, stated as
// the spec functions Verus dispatches comparison contracts through. Nothing
// here is inferred from a derive; every operator below is the trait's
// PROVIDED body, so its ordinary ensures and `default_ensures` both apply.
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

fn ahead(a: Seq, b: Seq) -> (r: bool)
    ensures r == (a.0 > b.0),
{
    a > b
}

fn behind(a: Seq, b: Seq) -> (r: bool)
    ensures r == (a.0 < b.0),
{
    a < b
}

fn at_most(a: Seq, b: Seq) -> (r: bool)
    ensures r == (a.0 <= b.0),
{
    a <= b
}

fn at_least(a: Seq, b: Seq) -> (r: bool)
    ensures r == (a.0 >= b.0),
{
    a >= b
}

fn differs(a: Seq, b: Seq) -> (r: bool)
    ensures r == (a.0 != b.0),
{
    a != b
}

// `Ord::max`/`min` are provided bodies too.
fn later(a: u64, b: u64) -> (r: u64)
    ensures r >= a && r >= b && (r == a || r == b),
{
    a.max(b)
}

fn earlier(a: u64, b: u64) -> (r: u64)
    ensures r <= a && r <= b && (r == a || r == b),
{
    a.min(b)
}

// A type that states NO law (`obeys_cmp_spec() == false`, so the ordinary
// ensures are vacuous) but overrides `lt` with an explicit contract. The
// provided `max` must then be read through its `default_ensures`, which
// speak of `call_ensures(Self::lt, …)`: with `a <= b` the result is `b`.
pub struct Probe(pub u64);

impl vstd::std_specs::cmp::PartialEqSpecImpl for Probe {
    open spec fn obeys_eq_spec() -> bool { false }
    open spec fn eq_spec(&self, other: &Probe) -> bool { self.0 == other.0 }
}

impl PartialEq for Probe {
    fn eq(&self, other: &Probe) -> (r: bool) { self.0 == other.0 }
}

impl Eq for Probe {}

impl vstd::std_specs::cmp::PartialOrdSpecImpl for Probe {
    open spec fn obeys_partial_cmp_spec() -> bool { false }
    open spec fn partial_cmp_spec(&self, other: &Probe) -> Option<Ordering> { None }
}

impl PartialOrd for Probe {
    fn partial_cmp(&self, other: &Probe) -> (r: Option<Ordering>) { None }
    fn lt(&self, other: &Probe) -> (r: bool)
        ensures r == (self.0 < other.0),
    {
        self.0 < other.0
    }
}

impl vstd::std_specs::cmp::OrdSpecImpl for Probe {
    open spec fn obeys_cmp_spec() -> bool { false }
    open spec fn cmp_spec(&self, other: &Probe) -> Ordering { Ordering::Equal }
}

impl Ord for Probe {
    fn cmp(&self, other: &Probe) -> (r: Ordering) { Ordering::Equal }
}

fn pick(a: Probe, b: Probe) -> (r: Probe)
    ensures a.0 <= b.0 ==> r == b,
{
    a.max(b)
}

}
