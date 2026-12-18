# Regular padding and equal-size matchings

## Abstract

Regular padding and equal-size matchings

**Theorem 1.1 (Decomposition into equal-size partial matchings).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings.exists_projected_matchings`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings.exists_projected_matchings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pad the matrix with new rows and columns, giving every line sum d and keeping the block at new rows and new columns zero. Hall's theorem supplies a perfect matching in the positive support, which can be removed and the construction repeated. The zero block forces each matching to contain exactly k original pairs. The projected matchings recover every entry, and a row of weight d occurs in every matching.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings.exists_projected_matchings`
