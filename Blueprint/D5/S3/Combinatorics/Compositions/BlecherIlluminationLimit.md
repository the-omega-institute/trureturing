# The limiting proportion of northwest-lit square cells

## Abstract

Two-sided finite estimates and the limit for the lattice visibility count in Conjecture 32.

**Theorem 1.1 (Finite bounds for the lit-cell proportion).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit.totalCells_normalized_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit.totalCells_normalized_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For each n ≥ 3, divide the total lit-square count by n times 2 raised to n − 1. The result is at least 3/8 − 1/(8n) and at most 3/8 + 27/(8n). Combine the additive cell identity with the bounds for the mean node count at n, n − 1, and n − 2.

**Theorem 1.2 (The lattice-count limit for Conjecture 32).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit.totalCells_normalized_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit.totalCells_normalized_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Conjecture 32, p. 172, asks for the limit of the proportion of squares lit across all compositions of a given weight. It states, “The proportion of cells that are lit by North West light in compositions of n tends to 3/8 as n → ∞.” At each positive weight there are 2 raised to n − 1 ordered compositions and each contributes exactly n squares. The normalized aggregate thus has the stated denominator. The two finite error terms tend to zero as n tends to infinity over the naturals.

The numerator here counts squares by their lattice-corner predicate. The real-ray model uses the same count at each weight by the boundary-point equivalence in BlecherRealRay.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit.totalCells_normalized_bounds`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit.totalCells_normalized_tendsto`
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherIlluminationBounds](BlecherIlluminationBounds.md)
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts](BlecherIlluminationCounts.md)
