# Finite replacement and strictness under mixing

## Abstract

Finite replacement of independent arms preserves their expected maximum and individual second moments.

**Theorem 1.1 (A centered finite marginal as a mixture).**

Lean statement: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_centered_two_point_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_centered_two_point_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A centered finite probability law of positive second moment is a mixture of a possible atom at zero and centered two-point laws with one strictly negative and one strictly positive atom. The weights reconstruct the expectation of every real test function. Their sum over two-point components is strictly positive.

Write wᵢ for the mass at label i with value zᵢ. Assign a pair zᵢ < 0 < zⱼ the weight (zⱼ−zᵢ)wᵢwⱼ/b, where b is the sum of wⱼzⱼ over positive values. Centeredness makes b equal to the sum of −wᵢzᵢ over negative values. Positive second moment makes b positive. Each pair has a centered law with masses zⱼ/(zⱼ−zᵢ) and −zᵢ/(zⱼ−zᵢ) at the two values.

**Theorem 1.2 (Replacing one marginal).**

Lean statement: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_max_marginal_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_max_marginal_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite weighted sample of a square-integrable arm preserves its first and second moments and its expected maximum against an independent integrable competitor. The conditional objective x ↦ E[max(x,Y)] is 1-Lipschitz, so it is integrable against the original arm. Exact finite moment cubature then applies to the three functions together.

**Theorem 1.3 (Exact replacement of an independent family).**

Lean statement: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_independent_max_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_independent_max_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For M ≥ 2, an independent family of centered square-integrable real arms admits finite weighted marginals with the same expected maximum, mean zero in each arm, and the original variances as second moments. A second moment vanishes precisely when the original arm is almost surely zero.

Mutual independence factors the joint law into the product of the marginals. Fubini separates the arm being replaced from the maximum of the other current arms. Apply finite moment cubature to that arm and repeat on the updated product, preserving the expected maximum at every step.

**Theorem 1.4 (Strictness under mixing).**

Lean statement: `D5/S3/Estimation/WinnersBiasFiniteMarginals.strictness_transfer_centered_product_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasFiniteMarginals.strictness_transfer_centered_product_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each marginal assigns positive mass to the nondegenerate components. Selecting one positive-weight component per arm gives a product branch of positive weight. Its strict inequality makes the weighted sum strict when all other branches satisfy the nonstrict bound. Cauchy–Schwarz bounds the weighted mean of the square roots by the square root of the weighted mean.

## References

- Truth anchor: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_centered_two_point_mixture`
- Truth anchor: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_independent_max_moments`
- Truth anchor: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_max_marginal_moments`
- Truth anchor: `D5/S3/Estimation/WinnersBiasFiniteMarginals.strictness_transfer_centered_product_mixture`
- Dependency: [D5/S3/Analytic/Convexity/MeasurableFiniteMoments](../Analytic/Convexity/MeasurableFiniteMoments.md)
