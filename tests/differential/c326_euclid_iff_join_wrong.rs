// expect: fail @ 49
// Fail-closed negative control paired with c325: forgetting to reject `v == 3`
// in the negated disjunction guard breaks `spec_entry_ok(xs@[k])` and must
// fail closed at the exact same invariant span as Verus.
use vstd::prelude::*;
verus! {

pub proof fn lemma_euclid_three_level_va(i4: u64, i3: u64, i2: u64, va: u64)
    requires
        i4 < 256,
        i3 < 512,
        i2 < 512,
        (va >> 47) == 0,
        ((va >> 39) & 511) == i4,
        ((va >> 30) & 511) == i3,
        ((va >> 21) & 511) == i2,
    ensures
        ((i4 << 39) | (i3 << 30) | (i2 << 21)) <= va,
        va - ((i4 << 39) | (i3 << 30) | (i2 << 21)) < 2097152,
{
    assert(
        (i4 < 256 && i3 < 512 && i2 < 512
            && (va >> 47) == 0
            && ((va >> 39) & 511) == i4
            && ((va >> 30) & 511) == i3
            && ((va >> 21) & 511) == i2)
        ==> (
            (((i4 << 39) | (i3 << 30) | (i2 << 21)) <= va)
            && ((va - ((i4 << 39) | (i3 << 30) | (i2 << 21))) < 2097152)
        )
    ) by (bit_vector);
}

pub open spec fn spec_entry_ok(v: u64) -> bool {
    v != 1 && v != 2 && v != 3
}

pub fn check_all_entries_ok_buggy(xs: &[u64]) -> (ok: bool)
    requires
        xs@.len() < 1024,
    ensures
        ok ==> forall|k: int| 0 <= k < xs@.len() ==> spec_entry_ok(xs@[k]),
{
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            xs@.len() < 1024,
            0 <= i <= xs@.len(),
            forall|k: int| 0 <= k < i ==> spec_entry_ok(xs@[k]),
        decreases xs@.len() - i,
    {
        let v = xs[i];
        if v == 1 || v == 2 {
            return false;
        }
        i = i + 1;
    }
    true
}

} // verus!
