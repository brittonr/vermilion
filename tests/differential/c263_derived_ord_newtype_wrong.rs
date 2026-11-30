// expect: fail @ 14
use vstd::prelude::*;
verus! {
// The case as reported: a newtype whose order comes from `#[derive]`.
// Verus ignores a derived `PartialOrd`/`Ord` impl (it is an external body
// with no specification), so `a > b` reaches `PartialOrd::gt` through an
// abstract `Self`: the ordinary ensures alone, and `Seq` has no
// `PartialOrdSpecImpl` to define `obeys_partial_cmp_spec`/`partial_cmp_spec`.
// The postcondition is therefore not provable. Nothing may be inferred from
// the derive: no field-ordering lemma, no primitive comparison.
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub struct Seq(pub i64);
pub fn ahead(a: Seq, b: Seq) -> (r: bool)
    ensures r == (a.0 > b.0)
{ a > b }
// A primitive `max` in the same file is unaffected: `u64` has an
// `OrdSpecImpl` in vstd, so the provided body's contract is usable here.
pub fn later(a: u64, b: u64) -> (r: u64)
    ensures r >= a && r >= b
{ a.max(b) }
}
