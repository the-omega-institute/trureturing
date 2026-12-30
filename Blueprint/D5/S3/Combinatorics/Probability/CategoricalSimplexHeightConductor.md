# Exact simplex residue heights and categorical grid conductor

## Abstract

CategoricalSimplexHeightConductor

Continuation of the primitive-facet positive determinant conductor proof. For integral lifted rays, an arbitrary ambient integer vector can be reduced by flooring every real coefficient, even negative coefficients. The resulting integral parallelepiped representative has nonnegative height strictly below the ray-height sum and the correct residue. A nonzero integral lifted determinant supplies ambient spanning, and a supplied normalized coin threshold completes the desired height. The actual integer stripe grid and categorical capped marginal lift are obtained natively. The sharp numerical large-determinant bound includes the coprime, equal-height and mixed-height cases. The general normalized coin theorem, the geometric vertex selection and denominator certificates, terminal geometric facet existence, small determinant cases, and complete sharpness assembly remain separate written steps.

**Theorem 1.1 (Exact integral floor representative).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.floor_representative_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.floor_representative_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The floor of each real ray coefficient is an integer; subtracting those multiples gives the exact half-open fractional representation.

**Theorem 1.2 (Residue representative height bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.residue_height_representative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.residue_height_representative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every ray height is positive, and their shared divisor divides the difference between ambient input height and the integral representative height. Its height is nonnegative and strictly below the sum of the ray heights.

**Theorem 1.3 (Exact simplex height completion).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.simplex_height_completion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.simplex_height_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The supplied coin threshold applies to the residual height by exact integral divisibility, giving an integral cone point at the desired height with nonnegative real ray coefficients.

**Theorem 1.4 (Nonsingular lifted determinant supplies ambient spanning).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.integer_ray_span_of_det_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.integer_ray_span_of_det_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integral lifted ray panel has nonzero determinant, so its real inverse represents every ambient integer vector.

**Theorem 1.5 (Exact determinant-grid simplex height bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.stripe_grid_simplex_height_bound_of_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.stripe_grid_simplex_height_bound_of_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All lifted rays certify their own stripe grids at their own positive heights. The completed integer cone point has the desired scale and gives an actual stripe-grid numerator.

**Theorem 1.6 (Actual categorical capped table lift through the simplex).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.actual_capped_marginal_simplex_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.actual_capped_marginal_simplex_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant-grid simplex certificate composes with the actual categorical primitive-facet lift, producing a scaled integer table within caps and with each dependent literal marginal fixed.

**Theorem 1.7 (Sharp large-determinant arithmetic height comparison).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.large_determinant_height_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.large_determinant_height_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A direct polynomial inequality proves the height upper bound from the scale, dimension and determinant constraints, without division.

**Theorem 1.8 (All large-determinant simplex height cases).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.stripe_grid_large_determinant_all_heights`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.stripe_grid_large_determinant_all_heights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every permissible divisor and normalized maximum height, the sharp numerical threshold gives grid feasibility once the normalized coin threshold is supplied; the proof treats the divisor-one, normalized-maximum-one and mixed cases separately.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.actual_capped_marginal_simplex_lift`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.floor_representative_exact`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.integer_ray_span_of_det_ne_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.large_determinant_height_bound`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.residue_height_representative`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.simplex_height_completion`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.stripe_grid_large_determinant_all_heights`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor.stripe_grid_simplex_height_bound_of_det`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalPrimitiveFacetDescent](CategoricalPrimitiveFacetDescent.md)
