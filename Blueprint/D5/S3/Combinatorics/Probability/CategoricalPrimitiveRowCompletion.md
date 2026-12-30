# Primitive row completion and genuine relative facet descent

## Abstract

CategoricalPrimitiveRowCompletion

A primitive integral row has gcd one among its absolute coordinates, hence an actual signed integral Bezout vector. Its split linear functional has a free integer kernel of one smaller rank by the existing PID torsion-free finite-module theorem. Choosing a kernel basis and the split vector yields genuine two-sided inverse integral coordinate matrices, taking the primitive row to the first standard coordinate. The real chart of this hyperplane, the integer grid restriction, the exact projected strict point with retained weak constant rows, row-lattice generation and full-minor bound all compose into one genuine facet descent. The zero-dimensional chamber is separately solved. Existence of a suitable relative facet or terminal nonprimitive panel and the full repeated selection argument are the remaining geometric steps.

**Theorem 1.1 (Actual signed integral primitive-row Bezout vector).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_bezout`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_bezout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing gcd-one ideal characterization produces an integral coefficient for each coordinate, with its original sign restored.

**Theorem 1.2 (Split primitive kernel has the correct smaller integral rank).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.split_row_kernel_basis`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.split_row_kernel_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The functional splits by its Bezout vector; the kernel is a free finite module over the integers of exactly one smaller rank.

**Theorem 1.3 (Arbitrary-rank exact unimodular row completion).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_coordinate_completion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_coordinate_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two actual integral square matrices are inverse on both sides and transform the primitive integer row to the first standard coordinate.

**Theorem 1.4 (Exact primitive-row integer facet grid descent).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_grid_descent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_grid_descent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The prior exact facet grid equivalence no longer assumes a unimodular completion.

**Theorem 1.5 (Exact real stripe restriction on the affine hyperplane).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.real_facet_stripe_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.real_facet_stripe_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real chart preserves all the literal closed stripe inequalities and uses the very same integral lower endpoint translation as the integer grid.

**Theorem 1.6 (Genuine relative facet neighborhood projects to a strict stripe witness).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.relative_facet_projects_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.relative_facet_projects_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The genuine integral inverse gives the whole real hyperplane chart; a relative open feasible neighborhood becomes an interior point. Each nonconstant projected row is strict and any retained zero row remains weak.

**Theorem 1.7 (One complete genuine primitive facet descent).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_relative_facet_descent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_relative_facet_descent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a literal primitive supporting row and a genuine relative open neighborhood, the projected chamber has a strict feasible point, the same full-minor bound, full intrinsic row generation and exact integral grid lift at every scale.

**Theorem 1.8 (Zero-dimensional terminal grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.zero_dimension_stripe_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.zero_dimension_stripe_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the zero-dimensional real chamber is feasible, its unique parameter vector yields a grid point at every nonnegative integer scale, even with weak retained constant rows.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_relative_facet_descent`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_bezout`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_coordinate_completion`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.primitive_row_grid_descent`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.real_facet_stripe_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.relative_facet_projects_strict`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.split_row_kernel_basis`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion.zero_dimension_stripe_grid`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry](CategoricalStripeVertexGeometry.md)
