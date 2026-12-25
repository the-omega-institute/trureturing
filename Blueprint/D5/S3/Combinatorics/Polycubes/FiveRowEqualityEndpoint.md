# The exceptional face and its integer optimum

## Abstract

The exceptional face and its integer optimum

**Theorem 1.1 (The translated box coordinate has a sign for its direction).**

Lean statement: `D5/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint.boxDirection_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint.boxDirection_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate direction is always plus or minus one. For a fractional coordinate the positive direction goes from the nearer integer to the fractional coordinate. At an integral endpoint of a positive-width interval it goes into the box.

**Theorem 1.2 (The exceptional maximizing face has sharp grid loss).**

Lean statement: `D5/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint.recognized_face_has_sharp_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint.recognized_face_has_sharp_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consider a maximizing tight point of a box with integer endpoints. The four fractional coordinates have nearest-integer distances one sixth, one third, one third, and one third. Oriented from the nearest integers toward the fractional coordinates, their five rows have signs --++, -+-+, -++-, +---, and ++++. Every other coordinate is at an endpoint of a positive-width interval and has a signed inward column.

A threshold is at most the original grid optimum exactly when some legal integer point in the normalized box reaches it on every row, after doubling the row value and adding the original score offset.

At the nearest integer point for the four fractional coordinates, the row offsets relative to the floor of the normalized optimum are zero, zero, zero, one, and minus one. Row weights one, one, one, two, and one annihilate the four fractional columns. A positive-weight inward move could be combined with changes in the fractional coordinates to increase every row, contradicting optimality.

A nonzero integer move in a negative-weight direction makes the weighted row sum too small to reach the floor. All zero-weight sign columns are the four fractional columns and their negatives, so their integer moves can be absorbed into those coordinates. The normalized grid attains one below the floor and the real optimum is one sixth above it. Restoring the original scale gives a loss of seven thirds.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint.boxDirection_sign`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowEqualityEndpoint.recognized_face_has_sharp_gap`
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowEqualityCorner](FiveRowEqualityCorner.md)
