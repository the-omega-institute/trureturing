# All-dimension large determinant categorical conductor by genuine facet descent

## Abstract

CategoricalLargeDeterminantConductor

This module completes the universal closed-stripe conductor for every intrinsic determinant bound at least six and every dimension. A minimal finite subpresentation of literal stripe rows is chosen by its cardinality. Each retained row is nonredundant and admits a witness violating that row only. Interpolation from a strict point to this witness yields a genuine relative-open endpoint facet, with all other retained rows strict. If a retained row is primitive, the preceding native real and integral facet descent preserves the strict nonconstant-row condition, the full intrinsic row lattice, the full-minor bound and exact grid lifting. Otherwise the identical reduced carrier has an extreme vertex, giving an independent full panel of retained nonprimitive rows, whose determinant magnitude forces the logarithmic dimension restriction. Well-founded dimension induction composes this dichotomy with the already native terminal geometry, Cramer denominator, normalized coin and simplex-height results. At determinant at least six, no geometric selection, coordinate completion, dimension restriction, compactness, vertex, denominator, gcd, or coin assumption remains in the stripe theorem. The final capped categorical table theorem consumes the actual signed target and marginal kernel chart with a certified stripe contained in the box. Small determinant branches, original box-kernel chamber construction and full sharpness assembly remain separate.

**Theorem 1.1 (Finite minimal literal stripe subpresentation).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.minimal_stripe_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.minimal_stripe_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A least-cardinality row presentation of the same carrier has a witness violating each retained row while satisfying every other retained row.

**Theorem 1.2 (Nonredundant row gives an actual relative-open endpoint facet).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.nonredundant_row_relative_facet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.nonredundant_row_relative_facet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Interpolate a strict point and a selected one-row violation until the row reaches its lower or upper integral endpoint. Every other retained stripe remains strict, giving a genuinely open neighborhood within the supporting hyperplane.

**Theorem 1.3 (Nonzero nonprimitive row has common factor at least two).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.nonprimitive_row_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.nonprimitive_row_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The gcd of the absolute integer row coordinates supplies the exact integral factorization.

**Theorem 1.4 (Primitive genuine facet or logarithmic terminal dimension).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.primitive_facet_or_terminal_dimension`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.primitive_facet_or_terminal_dimension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Either a retained primitive row supports the genuine relative-open facet, or an extreme point of the equivalent minimal carrier supplies independent nonprimitive normal rows whose determinant magnitude is at least two to the ambient dimension.

**Theorem 1.5 (Complete large determinant stripe conductor in every dimension).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.large_determinant_all_dimension_stripe`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.large_determinant_all_dimension_stripe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every intrinsic full-minor bound at least six, the strict nonconstant-row feasible closed stripe carrier has an exact integer grid at every scale at least (D minus one) times (D minus two), by repeated genuine primitive facet descent or the native terminal theorem.

**Theorem 1.6 (Actual large determinant capped marginal conductor in every dimension).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.actual_capped_marginal_all_dimension_stripe`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.actual_capped_marginal_all_dimension_stripe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the literal signed integer target, verified actual marginal kernel chart, and stripe-contained-in-box certificate, the all-dimension conductor produces an integral table within its scaled caps and with every dependent literal categorical marginal equal to the scaled target.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.actual_capped_marginal_all_dimension_stripe`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.large_determinant_all_dimension_stripe`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.minimal_stripe_rows`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.nonprimitive_row_factor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.nonredundant_row_relative_facet`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor.primitive_facet_or_terminal_dimension`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion](CategoricalPrimitiveRowCompletion.md)
