# Centered Einstein Cauchy identities in three spatial dimensions

## Abstract

Centered Hamiltonian cancellation and gauge propagation from four initial slices.

**Theorem 1.1 (The Hamiltonian symbol and propagation of the gauge constraint).**

Lean statement: `D5/S3/Geometry/Lorentz/CenteredEinsteinCauchy.centered_einstein_cauchy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/CenteredEinsteinCauchy.centered_einstein_cauchy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three complex spatial difference symbols and a complex time symbol, the time-time component of the centered trace-reversed Einstein symbol on a symmetric tensor is the spatial Laplacian term plus the double spatial divergence.

For a sequence of compact-variable tensors K indexed by integer time, prescribe the four initial slices using the two indicated source slices. If K obeys the centered sourced wave recurrence and the source has zero scaled gauge divergence at each time, every K slice has zero scaled gauge divergence. The temporal width in the assertion is an algebraic parameter.

The proof calculates the divergence of the spatial numerator, cancels the constraints at all four initial slices, and propagates them in both directions by the homogeneous stride-two recurrence.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/CenteredEinsteinCauchy.centered_einstein_cauchy`
