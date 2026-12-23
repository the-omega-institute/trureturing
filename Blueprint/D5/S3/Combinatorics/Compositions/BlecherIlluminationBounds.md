# Bounds for northwest-lit nodes

## Abstract

An estimate for the skew maximum from composition lengths and tails of large parts.

**Theorem 1.1 (The mean node count differs from the mean length by at most two).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIlluminationBounds.totalNodes_normalized_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIlluminationBounds.totalNodes_normalized_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For n > 0, subtract (n + 1) / 2 from the average node count, which is the total divided by 2 raised to n − 1. The difference lies in the closed interval from zero to two. Complementation of the subsets of the n − 1 interior cuts gives the mean length. Count the excess of the maximum skew height over the length by its integer tails, bounding each tail by summing over possible positions of a tall part from the right.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIlluminationBounds.totalNodes_normalized_bounds`
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts](BlecherIlluminationCounts.md)
