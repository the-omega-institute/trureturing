# Colour normalization of ordered successors

## Abstract

Colour normalization of ordered successors

**Theorem 1.1 (Recovering the ordered successor list).**

$$next(p) = filter(p, d)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/SuccessorColourSymmetry.eq_filter_of_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A229641: exact-defect canonical three-colour arrays*. URL: <https://oeis.org/A229641>.

*Commentary.*

The filtered list contains every column whose transition from the source has cost d, in increasing order. Assume the colour swap preserves costs and transports each stored row up to permutation. If the stored rows are sorted and agree with the filter for every source whose first colour is zero, then they agree with the filter for every source. The inverse swap carries the known permutation back to the original source, where sortedness gives equality.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/SuccessorColourSymmetry.eq_filter_of_swap`
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/FiveRow/HardinA233178Recurrence](../../../../Combinatorics/TraceAvoidingArrays/FiveRow/HardinA233178Recurrence.md)
- Dependency: [D5/S3/StatisticalMechanics/Potts/StripDefects/DefectTransfer](../../StripDefects/DefectTransfer.md)
