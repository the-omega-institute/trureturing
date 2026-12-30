# Full-dimensional terminal stripe geometry and categorical conductor

## Abstract

CategoricalStripeVertexGeometry

The final full-dimensional closed stripe chamber is now shown to have a genuine affine simplex of extreme vertices and actual full active integer row panels. Its feasible stripe witness strict on all nonconstant rows gives interior, with retained zero rows only required to satisfy their weak constant inequalities; intrinsic integer row-lattice generation gives a full real row span, a nonsingular literal row panel and compactness through an inverse image of a compact interval box. At an extreme point the active rows span, since otherwise a nonzero common annihilating direction produces a symmetric displacement through the finite slack constraints. A finite-dimensional affine-span argument using the existing Krein-Milman theorem selects the actual extreme vertex simplex. These native results compose with previously verified Cramer denominators, normalized coins and simplex height completion: the terminal large-determinant chamber theorem no longer assumes compactness, vertex witnesses, denominators, normalized heights or coin thresholds. The dimension inequality, primitive facet geometric selection and iterative descent supplying it, and small determinant branches remain separate.

**Theorem 1.1 (Strict stripe point gives interior).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripe_interior_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripe_interior_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite nonconstant strict stripe constraints define an open subset of the closed stripe carrier. Retained zero rows impose only their weak constant endpoint condition, including equality.

**Theorem 1.2 (Nonvacuous retained zero row at its endpoint).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.retained_zero_row_strict_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.retained_zero_row_strict_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A literal zero row at its lower endpoint coexists with a nonconstant row having a strictly feasible point.

**Theorem 1.3 (Extreme point has no nonzero direction annihilating its active rows).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_no_active_annihilator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_no_active_annihilator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite slack constraints permit a small simultaneous symmetric displacement along a common active-row null direction, contradicting extremality unless that direction is zero.

**Theorem 1.4 (Active literal stripe normals span the real ambient space).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_active_normals_span`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_active_normals_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A proper span would yield a nonzero annihilating linear functional and hence a coordinate null direction forbidden by extremality.

**Theorem 1.5 (Extreme point supplies a nonsingular actual integer active panel).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_full_active_panel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_full_active_panel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full active row span admits an independent square selection of literal rows. The active endpoints provide integral right-hand sides.

**Theorem 1.6 (Actual intrinsic row lattice implies compact stripe carrier).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripeSet_compact_of_intrinsic_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripeSet_compact_of_intrinsic_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integer coordinate generation yields full real row span and a full independent literal row panel. Its finite interval image is bounded inside a compact box; the continuous inverse gives a compact superset of the closed stripe set.

**Theorem 1.7 (Actual affine-independent active vertex simplex).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripe_active_vertex_simplex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripe_active_vertex_simplex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The compact, convex stripe carrier with a strict point has full-dimensional affine span. The existing Krein-Milman theorem and closedness of affine subspaces imply its extreme vertices span, yielding an affine-independent simplex and the full active integer equations at each vertex.

**Theorem 1.8 (Complete large-determinant terminal stripe grid at the sharp scale).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.large_determinant_terminal_stripe`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.large_determinant_terminal_stripe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual intrinsic row generation, determinant bound, strict stripe witness and terminal dimension inequality suffice for the integer grid at the sharp numerical scale, by the composed native geometry, Cramer, coin and simplex-height results.

**Theorem 1.9 (Actual capped categorical marginal table from terminal stripe data).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.actual_capped_marginal_terminal_stripe_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.actual_capped_marginal_terminal_stripe_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terminal grid result composes with the earlier actual finite categorical marginal chart, producing an integer table within the scaled caps and preserving every dependent literal owner marginal.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.actual_capped_marginal_terminal_stripe_lift`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_active_normals_span`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_full_active_panel`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.extreme_no_active_annihilator`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.large_determinant_terminal_stripe`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.retained_zero_row_strict_witness`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripeSet_compact_of_intrinsic_rows`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripe_active_vertex_simplex`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry.stripe_interior_nonempty`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalVertexDenominator](CategoricalVertexDenominator.md)
