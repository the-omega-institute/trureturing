# Exact adjacent support for all finite cap urns

## Abstract

Exact adjacent support for all finite cap urns

**Theorem 1.1 (Hypergeometric secants increase strictly).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.true_secant_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.true_secant_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The active-to-one and two-to-one ratios come from literal binomial counts. A falling/rising factorial subtraction gives each secant, and the quadratic term forces strictness at all finite lengths.

**Theorem 1.2 (Exactly two adjacent urn rows are exposed on the positive-one window).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.literal_urn_exposed_face`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.literal_urn_exposed_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every literal positive-one count row lies above a chosen adjacent secant, with equality exactly for its two endpoints. The boundary zero-one rows, target feasibility, actual TV optimum and iid limit are attached in the written argument.

**Theorem 1.3 (Three-sample target knots satisfy an exact Pell equation).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.knot_ratio_iff_pell`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.knot_ratio_iff_pell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substituting the literal hypergeometric row identifies the target ratio 23/14 with norm 8085 in the quadratic Pell equation of discriminant 91.

**Theorem 1.4 (Actual three-sample urn knots occur at arbitrarily large lengths).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.unbounded_literal_three_sample_knots`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.unbounded_literal_three_sample_knots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The knot at ambient length 13 starts an explicit increasing affine recurrence induced by a quadratic unit. The optimal total-variation plateau is a separate written consequence, not part of the kernel statement.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.knot_ratio_iff_pell`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.literal_urn_exposed_face`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.true_secant_strict`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.unbounded_literal_three_sample_knots`
