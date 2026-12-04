# Center the three-node resolvent at its actual evaluation depth

## Abstract

The second correction at a moving depth

**Theorem 1.1 (The centered integral has a limit for arbitrary shrinking gaps).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection.moving_depth_integral_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection.moving_depth_integral_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix k in the natural numbers and put m = k+1 and N = pq(p+q). As ε tends to zero from above, let q tend to zero with 0 < p < q eventually. The three upper depths are 1, 1−p² and 1−q². The evaluation depth x tends to x₀ < 1/2. Put a = 1−x and Gₐ(s) = (1+s)⁻²(a+s)⁻ᵐ. Write Dₐ = −Gₐ′(0) and Hₐ(s) = (Gₐ(s) − Gₐ(0) + sDₐ)/s² for s > 0. The actual integral I(x) is 4/π times the half-line integral of Gₐ(u²)/[(u²+p²)(u²+q²)]. The quotient (NI(x) − 2Gₐ(0) + 2pqDₐ)/N tends to the half-line integral of H at a = 1−x₀ against du, with s = u² and prefactor 4/π.

The constant and linear subtractions use the zeroth and second moments of the gap kernel. Taylor's theorem bounds H for 0 < s ≤ 1. Positivity and monotonicity of G bound the original difference quotient for s ≥ 1. Together they give a common integrable bound proportional to 1/(1+u²) for a ≥ 1/2. The remaining gap factor lies in [0,1] and tends pointwise to one for u > 0.

Replacing only Dₐ by its limiting-depth value adds 2(D at the limiting depth − Dₐ)/(p+q). The derivative of x ↦ D₁₋ₓ is strictly positive at x₀. By the mean-value theorem the replacement preserves the limit exactly when x−x₀ = o(p+q). At x₀ = 0 with x = √q and p = q², the replacement sends the quotient to negative infinity.

**Theorem 1.2 (The actual derivative zero has the zero-depth coefficient after centering).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection.moving_depth_pole_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection.moving_depth_pole_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Under the same gap assumptions, fix odd k and take an eventual family of zeros z of the k-th residual derivative in (0, 1−q²). The leading threshold law implies z tends to zero. If P denotes the scaled pole at z, the exact balance gives P/z^(k+2) = I(z). With a = 1−z, the quotient (NP/z^(k+2) − 2a^(−m) + 2pqDₐ)/N tends to twice the sum of (k+3−j) times the central binomial coefficient at j divided by 4^j, for j from zero through k+2.

The limit concerns the centered pole readout at the zero. An expansion of the zero itself as an explicit function of the gaps is a separate problem.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection.moving_depth_integral_limit`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection.moving_depth_pole_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale](NymanThreeEndpointThresholdScale.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale](NymanVaryingEndpointThresholdScale.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection](NymanZeroDepthResolventCorrection.md)
