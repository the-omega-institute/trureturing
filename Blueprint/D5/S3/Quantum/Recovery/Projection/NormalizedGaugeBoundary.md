# Normalized gauge boundary at unit threshold

## Abstract

NormalizedGaugeBoundary

**Definition 1.1 (Normalized literal ordered triangle).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.NormalizedLiteralTriangle`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.NormalizedLiteralTriangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual literal source price, directed route and gauge data at normalized coefficient C=t+(1-t)ell in the ordered triangle.

**Theorem 1.2 (Normalized ordered gains become additive at unit threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.normalized_literal_triangle_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.normalized_literal_triangle_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual ordered route product yields an exact scaled identity, and converging finite normalized gains at threshold tending to one give the additive triangle relation by uniqueness of limits.

**Theorem 1.3 (Reflected normalized unit-radius boundary contradiction).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.reflected_normalized_boundary_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.reflected_normalized_boundary_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two convergent literal normalized triangle sequences feed the additive even and odd rank-one coordinate Gram determinants, contradicting a first limiting gain strictly between zero and one. The compactness, angular selection, and reflection reductions are supplied by the written stability theorem.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.NormalizedLiteralTriangle`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.normalized_literal_triangle_limit`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary.reflected_normalized_boundary_impossible`
- Dependency: [D5/S3/Quantum/Recovery/Projection/ReciprocalPlanarAtomArity](ReciprocalPlanarAtomArity.md)
