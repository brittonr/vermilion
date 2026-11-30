// expect: fail @ 12
// A false length claim: `live` is a filter, so only `<=` is provable
// (`lemma_filter_len`). Equality would need every element positive,
// which the contract does not say.
use vstd::prelude::*;
verus! {
pub open spec fn live(s: Seq<u64>) -> Seq<u64> {
    s.filter(|x: u64| x > 0)
}
// True only if nothing can be dropped; the contract does not say so.
proof fn keeps_everything(s: Seq<u64>)
    ensures live(s).len() == s.len(),
{
}
}
