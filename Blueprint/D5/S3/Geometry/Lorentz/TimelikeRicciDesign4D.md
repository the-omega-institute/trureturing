# Ricci curvature from sixteen timelike sectional coefficients

## Abstract

Sixteen fixed rational timelike pairs determine the Ricci contraction of an algebraic curvature tensor.

**Theorem 1.1 (A finite rational design for Ricci curvature).**

Lean statement: `D5/S3/Geometry/Lorentz/TimelikeRicciDesign4D.sixteen_timelike_ricci_design`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TimelikeRicciDesign4D.sixteen_timelike_ricci_design` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the marked four-dimensional Minkowski frame, both rational directions of every pair and their forward difference are future timelike. The observation at each pair is the sectional coefficient evaluated on its oriented bivector. If two real algebraic curvature tensors have equal profiles on these sixteen pairs, their Ricci contractions agree.

The integer measurement matrix has a square minor with a left inverse modulo nineteen. Four integral vectors belong to its measurement kernel and have zero Ricci contraction. Their independent coordinates outside the minor let one subtract a linear combination so the invertible minor controls all the remaining coordinates.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/TimelikeRicciDesign4D.sixteen_timelike_ricci_design`
- Dependency: [D5/S3/Geometry/Lorentz/WeylNullScreen](WeylNullScreen.md)
