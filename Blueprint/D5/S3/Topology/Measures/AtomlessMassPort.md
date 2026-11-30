# Atomless exact-mass selection

## Abstract

Exact measurable masses under genuine positive-set splitting.

**Definition 1.1 (Positive-set splitting).**

Lean statement: `D5/S3/Topology/Measures/AtomlessMassPort.IsAtomless`

*Formalization.* `D5/S3/Topology/Measures/AtomlessMassPort.IsAtomless` (`✓ std3`).

*Citation.* Meta Platforms, Inc. and affiliates (2026). *Atlas Lean exact-mass selection for genuinely atomless measures*. URL: <https://github.com/facebookresearch/atlas-lean/blob/98d835d6f29281bab2cf368ad447fc4ccd0114ee/MathlibExt/MeasureTheory/Measure/Atomless.lean>.

*Commentary.*

For an arbitrary measurable space X and measure mu, IsAtomless mu means that every measurable s of strictly positive measure contains a measurable t contained in s with strictly positive measure strictly smaller than mu(s). This is a property of all positive measurable sets. It is stronger than merely requiring singleton sets to have measure zero on an arbitrary measurable space.

**Theorem 1.2 (Every intermediate mass is attained).**

Lean statement: `D5/S3/Topology/Measures/AtomlessMassPort.isAtomless_exists_subset_measure_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AtomlessMassPort.isAtomless_exists_subset_measure_eq` (`✓ std3`). ∎

*Citation.* Meta Platforms, Inc. and affiliates (2026). *Atlas Lean exact-mass selection for genuinely atomless measures*. URL: <https://github.com/facebookresearch/atlas-lean/blob/98d835d6f29281bab2cf368ad447fc4ccd0114ee/MathlibExt/MeasureTheory/Measure/Atomless.lean>.

*Commentary.*

Let mu be a finite measure on any measurable space X and assume IsAtomless mu. For every measurable s and every extended nonnegative real t with t at most mu(s), there is a measurable u contained in s such that mu(u)=t. The zero measure, empty sets and targets zero or mu(s) are included. No topology, standard Borel structure, completeness or measurable-singleton assumption is imposed.

Successive splitting produces positive pieces of arbitrarily small mass. Choosing admissible increments and taking their increasing countable union attains the prescribed target by continuity from below. The adapted Atlas proof is the exact-mass supplier for compatible dyadic cuts, rather than an independent reconstruction of the same supplier.

The definition and exact-mass proof are adapted from facebookresearch/atlas-lean revision 98d835d6f29281bab2cf368ad447fc4ccd0114ee, MathlibExt/MeasureTheory/Measure/Atomless.lean. Copyright and the complete upstream license and intended-use notice are preserved in the source and docs/reports/lovasz-suppliers/atlas-LICENSE.txt. When the pinned upstream library supplies the equivalent genuinely atomless exact-mass theorem, its declaration can replace this adaptation.

## References

- Truth anchor: `D5/S3/Topology/Measures/AtomlessMassPort.IsAtomless`
- Truth anchor: `D5/S3/Topology/Measures/AtomlessMassPort.isAtomless_exists_subset_measure_eq`
