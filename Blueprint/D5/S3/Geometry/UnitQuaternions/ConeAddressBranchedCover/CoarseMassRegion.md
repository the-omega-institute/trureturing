# Coarse side probabilities of an address state

## Abstract

The exact region of the three side totals from the six address probabilities

**Theorem 1.1 (The coarse probability region).**

$$\operatorname{attainable}\left(x, y, z\right) \Leftrightarrow \operatorname{normalizedCoarseRegion}\left(x, y, z\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CoarseMassRegion.coarse_region_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both orientations contribute to the cross-side total. A positive semidefinite density factors into Gram rows, and the Hilbert–Schmidt Cauchy inequality gives the cross-side bound. Every nonnegative normalized triple satisfying the bound is realized on one corner per side by a two-by-two positive semidefinite matrix rescaled to trace one. Here normalizedCoarseRegion requires x, y and z to be nonnegative, their sum to be one, and z squared to be at most 4xy. [Original derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7436993940)

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CoarseMassRegion.coarse_region_iff`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout](SixCellReadout.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/GramFactors](../../../Quantum/AURICOmega/RetainedChildReadout/GramFactors.md)
