# Exact adjacent faces of normalized finite urn rows

## Abstract

Exact adjacent faces of normalized finite urn rows

**Theorem 1.1 (Hypergeometric secants increase strictly).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.true_secant_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.true_secant_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The active-to-one and two-to-one ratios come from literal binomial counts. A falling/rising factorial subtraction gives each secant, and the quadratic term orders consecutive secant slopes strictly for sample size at least three.

**Theorem 1.2 (Exactly two adjacent urn rows are exposed on the positive-one window).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.literal_urn_exposed_face`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.literal_urn_exposed_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For sample size m at least three and ambient size m+r, each secant indexed by k from 1 to r supports the comparison rows indexed by j from 1 to r+1. Exactly rows k and k+1 attain equality.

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

The knot at ambient length 13 starts an explicit increasing affine recurrence induced by a quadratic unit. The three-sample plateau theorem uses this recurrence to construct a common rational optimizer at two consecutive ambient sizes.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.knot_ratio_iff_pell`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.literal_urn_exposed_face`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.true_secant_strict`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.unbounded_literal_three_sample_knots`
