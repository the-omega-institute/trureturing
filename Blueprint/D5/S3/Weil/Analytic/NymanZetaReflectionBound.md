# Uniform zeta reflection near the critical line

## Abstract

Uniform zeta reflection near the critical line

**Theorem 1.1 (One reflection bound for all damping offsets through one quarter).**

Lean statement: `D5/S3/Weil/Analytic/NymanZetaReflectionBound.zeta_reflection_norm_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanZetaReflectionBound.zeta_reflection_norm_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Commentary.*

For every real height t and every real offset e between zero and one quarter, the norm of ζ at 1/2 − e + it is at most a uniform positive constant times (1 + |t|)^e times the norm of ζ at 1/2 + e + it.

At height |t| at least one, the horizontal derivative of the log norm of the real Gamma factor is bounded above by half of log(1 + |t|) plus 10. The two real parts are separated by 2e. The mean value bound, followed by exponentiation, bounds the Gamma norm ratio by exp(5) times (1 + |t|)^e.

At height |t| at most one, the Gamma norm ratio is continuous on the compact parameter rectangle and its denominator is positive. The completed zeta functional equation and conjugation convert the Gamma bounds into the stated comparison. The product form also applies at common zeros.

This is the reflection estimate used in Báez-Duarte's Lemma 2.2. The proof uses the functional equation and Gamma estimates for all offsets in the stated closed interval.

## References

- Truth anchor: `D5/S3/Weil/Analytic/NymanZetaReflectionBound.zeta_reflection_norm_le`
