# Finite replacement and strictness under mixing

## Abstract

Finite replacement of independent arms preserves their expected maximum and individual second moments.

**Theorem 1.1 (A centered finite marginal as a mixture).**

Lean statement: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_centered_two_point_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_centered_two_point_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take finitely many real values zᵢ with nonnegative weights wᵢ summing to one, zero weighted mean, and positive weighted second moment. There is a mixture of a possible atom at zero and centered two-point laws supported on pairs from sets of strictly negative and strictly positive labels. The mass at zero and all pair weights are nonnegative and together sum to one. The total pair weight is positive, and the same mixture reconstructs the weighted expectation of every real test function.

Write wᵢ for the mass at label i with value zᵢ. Assign a pair zᵢ < 0 < zⱼ the weight (zⱼ−zᵢ)wᵢwⱼ/b, where b is the sum of wⱼzⱼ over positive values. Centeredness makes b equal to the sum of −wᵢzᵢ over negative values. Positive second moment makes b positive. Each pair has a centered law with masses zⱼ/(zⱼ−zᵢ) and −zᵢ/(zⱼ−zᵢ) at the two values.

**Theorem 1.2 (Replacing one marginal).**

Lean statement: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_max_marginal_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_max_marginal_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be a square-integrable real function on a probability space with measure P, and Y an integrable real function on a probability space with measure Q. There are finitely many points of the P-space with nonnegative weights summing to one. At those points, the weighted sums of X, X² and the Q-expectation of max(X,Y) equal their respective P-integrals. The last integral is the nested expectation with P outside and Q inside. The objective x ↦ E_Q[max(x,Y)] is 1-Lipschitz, so its composition with X is integrable. Exact finite moment cubature matches the three integrals with the same sample and weights.

**Theorem 1.3 (Exact replacement of an independent family).**

Lean statement: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_independent_max_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_independent_max_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For M ≥ 2, let M mutually independent, centered, square-integrable real arms share a probability space. Each arm admits a finite labeled marginal with nonnegative weights summing to one, zero weighted mean, and weighted second moment equal to the original variance. The product-weighted sum of the maximum equals the original expected pointwise maximum. Each weighted second moment vanishes precisely when its original arm is zero almost surely on the original space.

Mutual independence factors the joint law into the product of the marginals. Fubini separates the arm being replaced from the maximum of the other current arms. Apply finite moment cubature to that arm and repeat on the updated product, preserving the expected maximum at every step.

**Theorem 1.4 (Strictness under mixing).**

Lean statement: `D5/S3/Estimation/WinnersBiasFiniteMarginals.strictness_transfer_centered_product_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/WinnersBiasFiniteMarginals.strictness_transfer_centered_product_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite index set with a finite component set per index, take nonnegative weights summing to one at each index. Each index has a designated subset of components of positive total weight. For every component tuple a, take a real F(a), a nonnegative V(a), and a common constant c ≥ 0. Assume F(a) ≤ c√V(a) for every tuple, with strict inequality if all its components are designated.

Then the product-weighted sum of F is strictly below c times the square root of the product-weighted sum of V. Choosing one positive-weight designated component per index produces a strict branch with positive product weight. Cauchy–Schwarz bounds the weighted mean of the square roots by the square root of the weighted mean.

## References

- Truth anchor: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_centered_two_point_mixture`
- Truth anchor: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_independent_max_moments`
- Truth anchor: `D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_max_marginal_moments`
- Truth anchor: `D5/S3/Estimation/WinnersBiasFiniteMarginals.strictness_transfer_centered_product_mixture`
- Dependency: [D5/S3/Analytic/Convexity/MeasurableFiniteMoments](../Analytic/Convexity/MeasurableFiniteMoments.md)
