# The half-line residual and shifted ξ energy

## Abstract

First-order energy of the continuously weighted Nyman residual

**Theorem 1.1 (Uniform first-order coefficient).**

Lean statement: `D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer.weighted_nyman_halfline_first_order`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer.weighted_nyman_halfline_first_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Acknowledgement.* Jean-François Burnol (2003). *On an analytic estimate in the theory of the Riemann Zeta function and a Theorem of Baez-Duarte*. URL: <https://arxiv.org/abs/math/0202166v1>.

*Commentary.*

Let A(ε,k) be the squared L² norm on the positive half-line of the actual synthesis x^(kε) Fε(x) plus the indicator of (0,1]. As ε decreases to zero, A(ε,k)/ε converges uniformly for 0 ≤ k ≤ 1. Put λ = k/(1+k). The limit is (1+k)[4π(1−λ)S₁ − G(4λ(1−λ))]. Here S₁ weights each zero's multiplicity by the centered Cauchy density of scale 1/2 at its signed ordinate. G weights each single-zero deficit integral by that density at the same ordinate, with the multiplicity entering the deficit function.

`D5/S3/Weil/Analytic/NymanMellinArithmetic.arithmetic_residual_norm_sq` expresses the arithmetic norm in the measure dt/(2π). The completed amplitude enters that measure by using the Cauchy density 1/[2π(t²+1/4)] and dividing the amplitude by 1/2+it. The bound in `D5/S3/Weil/Analytic/NymanCompletionFactorError.uniform_completion_factor_mellin_error` and contraction of the completed quotient bound the difference of their norms by Kε. The comparison uses 0 < ε ≤ 1/8. The frozen theorem `D5/S3/Zeros/GRH.riemannHypothesis` gives ζ(s₊) ≠ 0 at the right-shifted point s₊ = 1/2 + (1+k)ε + it. `D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy_first_order` gives the ξ Poisson coefficient at scale h = (1+k)ε, observation-height ratio λ = k/(1+k), and deficit depth 4λ(1−λ).

The finite sharp-cutoff Mellin calculation at k = 0 is in Báez–Duarte, §2.2. Burnol, Theorem 4.1, gives the conditional Mellin transport at k = 1 with damping 2ε. The uniform energy comparison here covers the actual continuously weighted family in Appendix M of the English and Chinese editions of Quantum Geometry.

**Theorem 1.2 (Uniform remainder for the energy difference).**

Lean statement: `D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer.halfline_poisson_gap_uniform_little_o`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer.halfline_poisson_gap_uniform_little_o` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Bε be the shifted ξ scattering quotient. Write P(ε,k) for the integral of |1−Bε(t+ikε)|² against the centered Cauchy measure of scale 1/2. The normalized difference (A(ε,k)−P(ε,k))/(ε√ε) tends to zero uniformly for 0 ≤ k ≤ 1 as ε decreases to zero.

Away from the countable zero ordinates, differentiability of ξ gives pointwise convergence of the completed residual divided by √ε, uniformly in k. The first-order Poisson upper bound controls its squared integral. The completion error divided by ε has a single square-integrable majorant. Splitting the cross term at a multiple of that majorant yields a dominated-convergence term and a tail bounded by the squared integral. The squared correction contributes a term of order √ε after normalization.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy_first_order`
- Truth anchor: `D5/S3/Weil/Analytic/NymanCompletionFactorError.uniform_completion_factor_mellin_error`
- Truth anchor: `D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer.halfline_poisson_gap_uniform_little_o`
- Truth anchor: `D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer.weighted_nyman_halfline_first_order`
- Truth anchor: `D5/S3/Weil/Analytic/NymanMellinArithmetic.arithmetic_residual_norm_sq`
- Truth anchor: `D5/S3/Zeros/GRH.riemannHypothesis`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy](../../Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy](../../Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanTailCentering](../../Observer/Hilbert/NymanTailCentering.md)
- Dependency: [D5/S3/Weil/Analytic/NymanCompletionFactorError](NymanCompletionFactorError.md)
- Dependency: [D5/S3/Weil/Analytic/NymanMellinArithmetic](NymanMellinArithmetic.md)
- Dependency: [D5/S3/Weil/ZeroData/UnconditionalCanonicalZeroData](../ZeroData/UnconditionalCanonicalZeroData.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
