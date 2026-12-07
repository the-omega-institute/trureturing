# The arithmetic symbol on the critical line

## Abstract

Mellin transform of the actual weighted Nyman synthesis

**Theorem 1.1 (Almost-everywhere identification).**

Lean statement: `D5/S3/Weil/Analytic/NymanMellinArithmetic.actual_mellin_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanMellinArithmetic.actual_mellin_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Acknowledgement.* Jean-François Burnol (2003). *On an analytic estimate in the theory of the Riemann Zeta function and a Theorem of Baez-Duarte*. URL: <https://arxiv.org/abs/math/0202166v1>.

*Commentary.*

For 0 < ε ≤ 1/4 and 0 ≤ k ≤ 1, put s₀(t) = 1/2 + it and s±(t) = s₀(t) + (k ± 1)ε. Apply the logarithmic half-density isometry to the weighted infinite synthesis and take its L² Fourier transform at −t/(2π). For almost every t this gives −ζ(s₋)/(s₋ ζ(s₊)).

Báez–Duarte, §2.2, equations (2.6)–(2.7), gives the fractional-part Mellin calculation for sharp cutoffs at k = 0. Burnol, Theorem 4.1, identifies the k = 1 Mellin transform under square integrability, with his damping parameter equal to 2ε. The continuously reweighted Riesz identification uses the strong half-line convergence and the endpoint argument below.

The Riesz cutoff estimate gives strong convergence on the positive half-line. The finite Mellin integrals give pointwise convergence on the Fourier side. The reciprocal-zeta estimate uses `D5/S3/Zeros/GRH.riemannHypothesis` for nonvanishing at s₊. A subsequence of the strong Fourier limit converges almost everywhere, where it agrees with the pointwise limit of the same finite transforms when Re s₊ < 1.

At ε = 1/4 and k = 1 the endpoint half-line weights dominate the difference as k increases to one, giving strong L² convergence. On a Fourier subsequence the previously identified symbols converge to the boundary quotient for t ≠ 0. The single pole frequency is a Lebesgue null set.

**Theorem 1.2 (Squared norm of the arithmetic residual).**

Lean statement: `D5/S3/Weil/Analytic/NymanMellinArithmetic.arithmetic_residual_norm_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanMellinArithmetic.arithmetic_residual_norm_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding the unit-interval indicator adds 1/s₀(t) to the symbol. Plancherel and the frequency substitution ξ = −t/(2π) express the squared half-line norm as the squared symbol integrated against dt/(2π). This holds over the same parameter range.

The English and Chinese editions of Quantum Geometry discuss both identities in Appendix M, in the passage on continuous weights and recovery by multiplicity. The completion-factor comparison there uses the smaller damping range 0 < ε ≤ 1/8.

## References

- Truth anchor: `D5/S3/Weil/Analytic/NymanMellinArithmetic.actual_mellin_limit`
- Truth anchor: `D5/S3/Weil/Analytic/NymanMellinArithmetic.arithmetic_residual_norm_sq`
- Truth anchor: `D5/S3/Zeros/GRH.riemannHypothesis`
- Dependency: [D5/S3/Weil/Analytic/NymanCompletionFactorError](NymanCompletionFactorError.md)
- Dependency: [D5/S3/Weil/Analytic/NymanContinuousRieszRate](NymanContinuousRieszRate.md)
- Dependency: [D5/S3/Weil/Analytic/NymanDampedMobiusRiesz](NymanDampedMobiusRiesz.md)
- Dependency: [D5/S3/Weil/Analytic/NymanMellinL2](NymanMellinL2.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
