# Restricted tests of the integrated explicit formula

## Abstract

Restricted tests of the integrated explicit formula

**Definition 1.1 (Trivial-zero kernel on the positive log axis).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest.archimedeanKernel`

*Formalization.* `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest.archimedeanKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At positive u the kernel is exp(-u/2)/(exp(2u)-1). It is the sum of the shifted exponential modes indexed by j >= 1. The bound u G(u) <= 1/2 permits integration against tests that vanish at the origin.

**Theorem 1.2 (Zero-occurrence cosine sum on the closed gap).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest.hasSum_cosine_of_integrated_explicit_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest.hasSum_cosine_of_integrated_explicit_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real even C^2 test whose topological support lies in [-log 2, log 2] and whose value vanishes at zero, sum the cosine transforms at the ordinates of the actual nontrivial zeros. The occurrence equivalence counts both signs and repeats each zero according to its analytic order. The cosine transforms are absolutely summable. Their sum equals twice the integral of (exp(u/2)-G(u)) times the test over positive u, where the product is integrable.

The frozen classical riemannHypothesis in D5.S3.Zeros.GRH supplies real part one half for every occurrence. Pair the real part of the normalized integrated zero series with the test's shifted second derivative. Evenness forces the first derivative to vanish at zero. The test and its first derivative vanish on the exterior rays and hence at both endpoints by continuity. Two integrations by parts cancel the reciprocal-square weights. On the arithmetic side the integrated Mangoldt ramp vanishes below log 2, and the elementary terms pair to the negative pole mode. Pair the original summable trivial-zero coefficients before applying integration by parts to their individual modes. The differentiated modes then sum to G on the positive half-line. Evenness doubles the cosine integrals.

This identity is the restricted-test step in the direct explicit-formula approach to Hyman’s Open Problem 3. The Lean step from the smoothed zero counts to the sharp digit intervals and the resulting zero-side digit limit remains open.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest.archimedeanKernel`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest.hasSum_cosine_of_integrated_explicit_formula`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/RHPrimeWindowMean](../RHPrimeWindowMean.md)
- Dependency: [D5/S3/Zeros/GRH](../../../../Zeros/GRH.md)
