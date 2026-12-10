// expect: pass
// Positive parity test for Wave 4 pure-Lean proof automation:
// 1. Multi-level Euclidean bitfield decomposition (`bor`/`shl` <-> `shr`/`band`
//    with nested power-of-two quotients in `vrml_bitvec_arith`).
// 2. Boolean (`Iff`) branch-join preservation inside a loop (`tryBranchJoinClose`).
// 3. `band`-bounded `usize` index clipping (`vrml_band_lt_usizeMod`) and
//    negated disjunction splitting (`normalizeImpFalse` with `not_or`).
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

pub fn check_all_entries_ok(xs: &[u64]) -> (ok: bool)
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
        if v == 1 || v == 2 || v == 3 {
            return false;
        }
        i = i + 1;
    }
    true
}

pub fn flag_branch_join(xs: &[u64], limit: usize) -> (seen: bool)
    requires
        limit <= xs@.len(),
        limit < 1024,
    ensures
        seen ==> limit > 0,
{
    let mut seen: bool = false;
    let mut i: usize = 0;
    while i < limit
        invariant
            limit <= xs@.len(),
            limit < 1024,
            0 <= i <= limit,
            seen ==> i > 0,
        decreases limit - i,
    {
        if xs[i] != 0 {
            seen = true;
        }
        i = i + 1;
    }
    seen
}

pub fn masked_slot_index(raw: u64) -> (idx: usize)
    ensures
        idx < 512,
        idx as int == (raw & 511) as int,
{
    assert((raw & 511) < 512) by (bit_vector);
    (raw & 511) as usize
}

} // verus!
