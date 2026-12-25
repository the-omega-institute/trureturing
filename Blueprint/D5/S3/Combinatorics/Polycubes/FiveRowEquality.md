# Equality in the five-row rectangular rounding bound

## Abstract

Equality in the five-row rectangular rounding bound

**Theorem 1.1 (The sharp loss has exactly one oriented fractional pattern).**

Lean statement: `D5/S3/Combinatorics/Polycubes/FiveRowEquality.rectangle_exceptional_shape_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowEquality.rectangle_exceptional_shape_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let distance and radius be natural numbers and let a nonempty family of at most five feasible positive sets cover every feasible positive set by inclusion. Fix a maximizing extreme point of the real grouped score polyhedron. Write U for its score and P for the best score on the original parity grid.

Subtract the lower endpoint from each mixed-group coordinate and halve the difference. For each fractional coordinate, orient from its nearest integer toward the point. The loss U minus P is seven thirds if and only if four coordinates are fractional, the distances to their nearest integers can be ordered as one sixth, one third, one third, and one third, and the five cover rows have oriented coefficients --++, -+-+, -++-, +---, and ++++ after a permutation of the rows, where plus denotes one and minus denotes minus one.

Affine normalization preserves the real maximizing vertex. Exact membership compression identifies the normalized integer thresholds with the original-grid thresholds. The strict corner test gives the necessity, and the signed inward moves at the recognized face give the converse.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowEquality.rectangle_exceptional_shape_iff`
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowEqualityCorner](FiveRowEqualityCorner.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint](FiveRowEqualityEndpoint.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding](FiveRowSharpRounding.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowVertex](FiveRowVertex.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowEvenRadius](FourRowEvenRadius.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
