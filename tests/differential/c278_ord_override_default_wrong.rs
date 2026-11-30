// expect: fail @ 49
use vstd::prelude::*;
verus! {

use core::cmp::Ordering;

// The control for a PROVIDED method that is overridden. `Ord::max` is the
// trait's provided body, and its `default_ensures` speak of
// `call_ensures(Self::lt, …)`; they must be assumed only when the call
// runs that body. Here `obeys_cmp_spec()` is false (so the ordinary
// ensures are vacuous) and the impl overrides `max` with a body returning
// `Odd(0)` and no contract of its own. With `a = Odd(1)`, `b = Odd(2)` the
// result is neither input, so the claim below is genuinely false — not
// merely unspecified. Only the provided body's `default_ensures` could
// "prove" it, which is exactly the unsoundness this control rejects.
pub struct Odd(pub u64);

impl vstd::std_specs::cmp::PartialEqSpecImpl for Odd {
    open spec fn obeys_eq_spec() -> bool { false }
    open spec fn eq_spec(&self, other: &Odd) -> bool { self.0 == other.0 }
}

impl PartialEq for Odd {
    fn eq(&self, other: &Odd) -> (r: bool) { self.0 == other.0 }
}

impl Eq for Odd {}

impl vstd::std_specs::cmp::PartialOrdSpecImpl for Odd {
    open spec fn obeys_partial_cmp_spec() -> bool { false }
    open spec fn partial_cmp_spec(&self, other: &Odd) -> Option<Ordering> { None }
}

impl PartialOrd for Odd {
    fn partial_cmp(&self, other: &Odd) -> (r: Option<Ordering>) { None }
}

impl vstd::std_specs::cmp::OrdSpecImpl for Odd {
    open spec fn obeys_cmp_spec() -> bool { false }
    open spec fn cmp_spec(&self, other: &Odd) -> Ordering { Ordering::Equal }
}

impl Ord for Odd {
    fn cmp(&self, other: &Odd) -> (r: Ordering) { Ordering::Equal }
    fn max(self, other: Odd) -> (r: Odd) { Odd(0) }
}

fn either(a: Odd, b: Odd) -> (r: Odd)
    ensures r == a || r == b,
{
    a.max(b)
}

}
