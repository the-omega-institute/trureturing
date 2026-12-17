# Diagonal escape from a short moment kernel

## Abstract

A short finite moment window cannot have a diagonal-invariant kernel at distinct nodes.

**Theorem 1.1 (A short moment kernel contains a vector that leaves it under one shift).**

Lean statement: `D5/S3/Analytic/GoldenTomography/ShortMomentInvariance.short_moment_escape`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/GoldenTomography/ShortMomentInvariance.short_moment_escape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a finite family of distinct nodes over a field label n amplitudes, and observe their first m scalar moments, with 0 < m < n. There exists a nonzero amplitude vector with vanishing observed moments for which multiplying each amplitude by its node gives a nonzero observation.

The finite-dimensional rank bound first supplies a nonzero vector in the kernel. If every vector in the short kernel stayed there under node multiplication, iteration would give every higher scalar moment equal to zero. In particular the matching n-moment window would vanish. Its known Vandermonde injectivity contradicts the nonzero vector.

The obstruction applies to finite wall rows consisting of successive phase moments. It concerns the finite observation map and its diagonal action.

## References

- Truth anchor: `D5/S3/Analytic/GoldenTomography/ShortMomentInvariance.short_moment_escape`
- Dependency: [D5/S3/Analytic/GoldenTomography/FiniteVandermondeTomography](FiniteVandermondeTomography.md)
