# Genkin’s layer bound at width 38

## Abstract

Every binary coloring of the 3 × 38 × 41 grid contains a monochromatic box.

**Definition 1.1 (Box-free coloring at the layer bound).**

Lean statement: `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.claim`

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.claim` (`✓ std3`).

*Citation.* Vadim Genkin (2026). *Box-free colorings of three-dimensional grids: an 11-cube, a Fano construction and new values of N(a, b)*. DOI: [10.5281/zenodo.24928303](https://doi.org/10.5281/zenodo.24928303). URL: <https://zenodo.org/records/24928303>.

*Commentary.*

The claim asserts the existence of a binary coloring of the 3 × 38 × 41 grid with no monochromatic box. A box consists of two distinct rows, two distinct columns and two distinct layers. It is monochromatic when all eight combinations of those coordinates have a common color.

**Theorem 1.2 (Height 41 is impossible).**

Lean statement: `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.result` (`✓ std3`). ∎

*Resolves.* `Problems/genkin-2026-layer-bound-width-38` (refuted) by `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"genkin-2026-layer-bound-width-38","declaration_gid":"D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Box-free colorings of three-dimensional grids: an 11-cube, a Fano construction and new values of N(a, b)*. DOI: [10.5281/zenodo.24928303](https://doi.org/10.5281/zenodo.24928303). URL: <https://zenodo.org/records/24928303>.

*Commentary.*

At width 38, the six balanced label sizes are four sixes and two sevens. They give 102 monochromatic rectangles per layer in Genkin’s formula. Dividing the 4218 available rectangle slots by 102 and rounding down gives the layer bound of 41.

In each column of each layer, choose two rows of the same color. The unordered row pair and its common color give six possible labels. One label occurs at least 260 times. Its columns in each layer form a block, and a repeated column pair across blocks would give a monochromatic box.

For a block of size d, six times d is at most the number of its pairs plus 21. The budget of 703 column pairs forces exactly 260 incidences and at most four units of total excess in these inequalities. The blocks through any column cover disjoint sets of other columns. Each block also meets each other block in at most one column. Together these counts bound the block sizes by seven and force exactly six columns of replication six.

Each size-seven block contains at least two replication-six columns. The fifteen pairs among the six columns give at most thirty incidences with size-seven blocks. At each of these columns, six blocks must cover all but its uncovered neighbors. At most eight neighbors are uncovered in total across all columns, so the six columns require at least thirty-four size-seven incidences. This contradiction gives a monochromatic box and implies N(3,38) is at most 40.

## References

- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.claim`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.result`
- Dependency: [D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine](GenkinWidthThirtyNine.md)
