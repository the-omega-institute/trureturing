# Finite coefficient recurrences

## Abstract

Finite coefficient recurrences.

**Theorem 1.1 (Finite coefficient recurrences).**

Lean statement: `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.pairCoeff_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.pairCoeff_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deleting a corner pair shifts total size by a+b and degree by one when the coordinates differ. For a chain missing the corner, the two smaller rectangles cover the remaining possibilities, and their overlap is the rectangle with both bounds reduced.

**Theorem 1.2 (Bounded increasing middle lists).**

Lean statement: `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.m_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.m_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1 ≤ a < b, removing both endpoints shifts the total size by a+b and degree by one. Lists that omit an endpoint belong to the union of the two narrowed intervals. An empty interval admits the empty list, and a diagonal interval admits exactly the repeated copies of its endpoint.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.m_recurrence`
- Truth anchor: `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.pairCoeff_recurrence`
- Dependency: [D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Foundations](Foundations.md)
- Dependency: [D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Reconstruction](Reconstruction.md)
