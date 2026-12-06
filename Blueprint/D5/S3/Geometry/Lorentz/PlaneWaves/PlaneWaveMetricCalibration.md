# Metric calibration in a marked null frame

## Abstract

Invariant bilinear forms in a marked null frame.

**Theorem 1.1 (Two independent null rotations leave two metric coefficients).**

Lean statement: `D5/S3/Geometry/Lorentz/PlaneWaves/PlaneWaveMetricCalibration.invariant_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/PlaneWaves/PlaneWaveMetricCalibration.invariant_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real symmetric four-dimensional bilinear form is preserved by two marked null rotations with independent screen directions exactly when the form is a linear combination of the reference null metric and the square of the marked null covector. The negative of the pairing between the null axes supplies the reference metric coefficient, and the value on the complementary null vector supplies the second coefficient. The equivalence includes degenerate invariant forms.

Multiplying a preservation equation by an inverse rotation separates the infinitesimal generator using the difference of the positive and negative rotations. Linear independence separates the two screen generators. Their equations determine the matrix entries. Direct multiplication proves invariance for every form in the resulting family.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/PlaneWaves/PlaneWaveMetricCalibration.invariant_iff`
