# Mass and dipole conditions for a finite Ward source

## Abstract

A finite signed density has an exact compact conservation criterion.

**Theorem 1.1 (Compact symmetric stress completion).**

Lean statement: `D5/S3/Geometry/Lorentz/CompactWardDensity.ward_completion_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/CompactWardDensity.ward_completion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Work with spatial translation polynomials indexed by a finite set over a commutative integral domain. Choose a nonzero time factor k and a coefficient half satisfying half+half=1. The density rho has zero evaluation and zero first derivative evaluations at the all-ones spatial point exactly when a current J and symmetric stress S satisfy the two forward-shift Ward equations with factors C(k) and X_i−1.

Factoring the density into pairs of spatial shifts and averaging the potential with its transpose gives a symmetric stress potential. Multiplying by the time factor gives the current and stress. Conversely, eliminating the current shows that the density times k squared is in the square of the spatial augmentation ideal. Evaluation and differentiation at one give the required moments after canceling k squared.

For coefficients in rational time polynomials and time factor z_0−1, this yields the slice-wise mass and dipole criterion. Conservation gives existence of the signed completion. Its transverse stress may vary among completions.

Exact lattice replay https://github.com/the-omega-institute/trureturing-experiments/blob/46e4aed575cbdb9baf0a9130ec6d3a138b00a214/experiments/quantum-geometry/compact-ward-density/README.md

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/CompactWardDensity.ward_completion_iff`
