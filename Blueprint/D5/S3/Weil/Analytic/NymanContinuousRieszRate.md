# A uniform half-line cutoff rate

## Abstract

Riesz convergence across the continuous Nyman weights

**Theorem 1.1 (Fixed-damping squared cutoff error).**

Lean statement: `D5/S3/Weil/Analytic/NymanContinuousRieszRate.halfline_rate_continuous_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanContinuousRieszRate.halfline_rate_continuous_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix damping ε and exponent b with 0 < b < ε ≤ 1/4. Multiply both the actual infinite synthesis and its finite Riesz cutoff by x^(kε), for k in [0, 1]. Both functions belong to L² on the positive half-line. For cutoff X > 0 the squared distance is at most K X^(−2b), with K positive and chosen from ε and b alone.

On 0 < x ≤ 1 the multiplier has modulus at most one, so the original fixed-damping estimate for 0 < b < ε ≤ 1/4 controls the near part. For Re s > 1/2 and s ≠ 1, the needed nonvanishing ζ(s) ≠ 0 follows from `D5/S3/Zeros/GRH.riemannHypothesis`.

On x > 1 the fractional part is exactly 1/(nx) for n ≥ 1. The Riesz loss at each term is min(1, n/X), covering both the bias on retained terms and the omitted tail. The loss is at most (n/X)^b, so the absolute error is bounded by X^(−b)/x times a convergent power series in n. Squaring and integrating gives the same rate in the far part. The spectral identification of the L² limit requires a separate argument.

## References

- Truth anchor: `D5/S3/Weil/Analytic/NymanContinuousRieszRate.halfline_rate_continuous_weight`
- Truth anchor: `D5/S3/Zeros/GRH.riemannHypothesis`
- Dependency: [D5/S3/Weil/Analytic/NymanRieszHalflineRate](NymanRieszHalflineRate.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
