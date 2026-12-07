# Eleven-slot local ribbon partitions

## Abstract

Saturated local ribbons partition the proper nonempty cut subsets of an eleven-slot block.

**Definition 1.1 (The local subset).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.Local`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.Local` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A local vertex lists the chosen positions in strictly increasing order. It has the prescribed length and its positions range from zero to ten.

**Definition 1.2 (The selected local ribbon).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.localRibbon`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.localRibbon` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each row records its initial cuts followed by the indices of ten unit increments. For subset sizes one through five, the five tables have 1, 5, 15, 30 and 42 paths. A subset of size six through ten uses the table for the complementary size, with all unchosen positions reflected by the map i↦10−i.

Kernel replay compares the flattened rows with all increasing subsets of the given size, with multiplicities. It checks every row length and every adjacent pair for coordinatewise increase and a sum increase of one. These checks give total coverage, a unique ribbon through every vertex, and consecutive sums along each ribbon.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.Local`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.localRibbon`
