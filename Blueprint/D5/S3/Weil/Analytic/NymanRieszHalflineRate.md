# The fixed-damping Riesz rate on the positive half-line

## Abstract

The fixed-damping Riesz rate on the positive half-line

**Theorem 1.1 (Riesz cutoffs approximate the pointwise fractional-part series).**

Lean statement: `D5/S3/Weil/Analytic/NymanRieszHalflineRate.halfline_rate_fixed_damping`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanRieszHalflineRate.halfline_rate_fixed_damping` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Commentary.*

Fix damping e in (0, 1/4] and a shift b in (0, e). For x > 0, sum the terms x^(-e) μ(n)n^(-2e) {1/(nx)} over integers n ≥ 1. The finite approximation multiplies each term by 1 − n/X and sums through floor(X). Both functions belong to L²(0,∞). For every real X > 0 their squared distance is at most K X^(-2b) with a single positive constant K for the fixed e and b. Below X = 1 the cutoff is empty, and the only weight at X = 1 is zero. The bound there gives the result for 0 < X < 1 since X^(-2b) ≥ 1.

Báez–Duarte, §2.2, equations (2.6)–(2.7), gives the Mellin formula for the fractional part and its use with sharp cutoffs. Here subtracting two Riesz-weighted finite transforms cancels the reciprocal zeta term in the two arithmetic error estimates. Mellin–Plancherel with measure dt/(2π) bounds the physical-space difference. The pointwise series is absolutely convergent, so Fatou's lemma passes this bound to its actual fractional-part limit.

The frozen riemannHypothesis in D5.S3.Zeros.GRH gives zeta nonvanishing to the right of the critical line away from the pole, as needed in the arithmetic estimate. The Mellin error estimate uses e ≤ 1/4 and b < e. The constant here depends on the fixed damping. The limit of vanishing damping requires a separate argument. The same cutoff and damping appear in Quantum Geometry, appendix M.

## References

- Truth anchor: `D5/S3/Weil/Analytic/NymanRieszHalflineRate.halfline_rate_fixed_damping`
- Dependency: [D5/S3/Observer/Hilbert/NymanHalflineMellinKernel](../../Observer/Hilbert/NymanHalflineMellinKernel.md)
- Dependency: [D5/S3/Weil/Analytic/NymanMellinL2](NymanMellinL2.md)
- Dependency: [D5/S3/Weil/Analytic/NymanRieszMellinError](NymanRieszMellinError.md)
- Dependency: [D5/S3/Weil/ZetaPntBounds/NymanWeightedFractionalInjectivity](../ZetaPntBounds/NymanWeightedFractionalInjectivity.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
