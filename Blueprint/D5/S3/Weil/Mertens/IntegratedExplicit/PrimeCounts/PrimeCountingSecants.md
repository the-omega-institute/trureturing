# Prime counting from the integrated explicit formula

## Abstract

Prime counting from the integrated explicit formula

**Theorem 1.1 (A power-saving estimate for inclusive prime counts).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PrimeCounts/PrimeCountingSecants.primeCounting_sub_logIntegral_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/PrimeCounts/PrimeCountingSecants.primeCounting_sub_logIntegral_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real x at least 2, the inclusive prime count differs from the integral of 1/log(t) from 2 to x by at most a fixed constant times x to the power 3/4.

The frozen riemannHypothesis in D5.S3.Zeros.GRH puts the zero occurrences on the critical line. The resulting square-root bound for the actual zero series, the trivial-zero mass bound and the frozen integrated von Mangoldt formula bound the integrated ramp error. The inclusive Mangoldt sum weighted by 1/n lies between the backward and forward secants of the actual ramps with step x to the power 3/4. Combining this with the exact finite ramp identity bounds Chebyshev's psi. The pinned prime-power and partial summation identities transfer this bound to the prime count.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PrimeCounts/PrimeCountingSecants.primeCounting_sub_logIntegral_bound`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/RHActualHSqrtBound](../RHActualHSqrtBound.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/WholeFormula](../WholeFormula.md)
- Dependency: [D5/S3/Zeros/GRH](../../../../Zeros/GRH.md)
