# Exact active vertex denominator certificates and large-determinant categorical grids

## Abstract

CategoricalVertexDenominator

An independent active integer row panel gives a real vertex an exact positive Cramer denominator bounded by the intrinsic full-minor maximum. Affine independence of the selected real vertices implies a nonsingular augmented matrix, and positive integral column scaling preserves its lifted ray determinant. The gcd normalization and finite maximum of the actual denominators are derived, not assumed. These exact lemmas compose the preceding primitive-facet, simplex-height and normalized coin modules into the large-determinant integer grid and actual capped categorical table, given the real affinely independent vertex simplex and verified active integer row equations. Existence of that geometric panel, primitive facet selection and coordinate completion, repeated geometric descent, and small determinant closure remain separate.

**Theorem 1.1 (Positive Cramer denominator from an actual integer panel).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.integer_cramer_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.integer_cramer_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For either sign of a nonzero integral determinant, a real solution of the active integer equations has integral numerator at the determinant's absolute value.

**Theorem 1.2 (Active vertex denominator respects the full-minor bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.active_stripe_vertex_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.active_stripe_vertex_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected row matrix is a literal full minor, and scaling a real stripe vertex by its derived positive denominator gives exact integer stripe-grid feasibility.

**Theorem 1.3 (Affine independence implies nonsingular augmented vertex matrix).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.augmented_det_of_affineIndependent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.augmented_det_of_affineIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The height-one augmented matrix has trivial kernel by the actual affine independence relation, hence its determinant is nonzero.

**Theorem 1.4 (Positively scaled lifted ray panel remains nonsingular).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.lifted_ray_det_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.lifted_ray_det_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying every augmented real vertex by its positive integral denominator gives the integral lifted ray matrix. The determinant scales by the product of those positive denominators.

**Theorem 1.5 (Exact gcd-one normalization of the ray denominators).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.normalize_denominators`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.normalize_denominators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The gcd of the positive integral heights is a positive divisor and the exact quotient weights have gcd one.

**Theorem 1.6 (Derived maximum normalized denominator).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.normalize_bounded_denominators`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.normalize_bounded_denominators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite maximum of the quotient heights is realized, so its product with the common gcd is at most the original height cap.

**Theorem 1.7 (Large-determinant stripe grid from verified active vertices).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.large_determinant_grid_from_active_vertices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.large_determinant_grid_from_active_vertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real vertex simplex with full integral active panels supplies all the ray height and normalized coin conditions of the preceding native grid conductor, at the sharp numerical scale.

**Theorem 1.8 (Actual capped categorical table from affine-independent active vertices).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.actual_capped_marginal_from_active_vertices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.actual_capped_marginal_from_active_vertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The verified active real vertex panel and literal marginal kernel give a scaled bounded integer table and exact equality of all dependent categorical marginals.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.active_stripe_vertex_denominator`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.actual_capped_marginal_from_active_vertices`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.augmented_det_of_affineIndependent`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.integer_cramer_denominator`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.large_determinant_grid_from_active_vertices`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.lifted_ray_det_ne_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.normalize_bounded_denominators`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalVertexDenominator.normalize_denominators`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor](CategoricalNormalizedCoinConductor.md)
