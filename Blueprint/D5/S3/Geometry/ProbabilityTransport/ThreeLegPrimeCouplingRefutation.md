# Incompatible clock couplings at two prime thresholds

## Abstract

Two prescribed perturbed costs on three common four-point marginals have no common minimum.

**Definition 1.1 (A common minimizing coupling).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.claim`

*Formalization.* `D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each of three states x, y, z has the uniform marginal on {-6, -1, 1, 6}. A joint table assigns an arbitrary nonnegative real weight to each triple and represents this marginal by requiring the four section sums in each direction to be 1/4. Write W = 2x + 3y + 4z. The two cost arrays have values max(W + 8, 0) and max(W - 2, 0), respectively, each with a pointwise addition in [0, 1/100]. The claim asserts the existence of two such cost arrays and one feasible table whose expectation for each cost is at most that of every other feasible table.

**Theorem 1.2 (No common minimizing coupling).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 64 integer inequalities compare the sum of the two unperturbed costs pointwise with 24 + W - a(x) - b(y) - c(z). In the state order of the claim the potentials are (7, 5, 4, 0), (9, 4, 3, 0), and (12, 9, 7, 0). Their joint expectation uses only the separate marginal constraints. Every feasible table has mean W equal to zero, and the expected sum of the two perturbed costs is at least 9.

For the first cost use the uniform table on (-6,-6,6), (-1,1,1), (1,6,-6), and (6,-1,-1). For the second cost use the uniform table on (-6,6,-1), (-1,-6,6), (1,-1,1), and (6,1,-6). Each list has the required marginal in every coordinate. Their respective unperturbed expectations are 8 and 3/4. Even with both allowed perturbations their sum is strictly below 9.

This finite result permits arbitrary dependence of the clock states. The spectral application additionally uses three fixed durations in the ratio 2:3:4, one shared independent zero ordinate, and the calibrated first-prime explicit formula. That application must establish that its two normalized costs satisfy the stated pointwise error bounds.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.claim`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ThreeLegPrimeCouplingRefutation.result`
