# Genkin’s layer bound at width 39

## Abstract

Every binary coloring of the 3 × 39 × 41 grid contains a monochromatic box.

**Definition 1.1 (Box-free coloring at the layer bound).**

Lean statement: `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.claim`

*Formalization.* `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.claim` (`✓ std3`).

*Citation.* Vadim Genkin (2026). *Box-free colorings of three-dimensional grids: an 11-cube, a Fano construction and new values of N(a, b)*. DOI: [10.5281/zenodo.24928303](https://doi.org/10.5281/zenodo.24928303). URL: <https://zenodo.org/records/24928303>.

*Commentary.*

The claim asserts the existence of a binary coloring of the 3 × 39 × 41 grid with no monochromatic box. A box consists of two distinct rows, two distinct columns and two distinct layers. It is monochromatic when all eight combinations of those coordinates have a common color.

**Theorem 1.2 (Height 41 is impossible).**

Lean statement: `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.result` (`✓ std3`). ∎

*Resolves.* `Problems/genkin-2026-layer-bound-width-39` (refuted) by `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"genkin-2026-layer-bound-width-39","declaration_gid":"D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Box-free colorings of three-dimensional grids: an 11-cube, a Fano construction and new values of N(a, b)*. DOI: [10.5281/zenodo.24928303](https://doi.org/10.5281/zenodo.24928303). URL: <https://zenodo.org/records/24928303>.

*Commentary.*

In each column of each layer, choose two rows of the same color. The unordered row pair and its common color give six possible labels. One label occurs at least 267 times. Its columns in each layer form a block, and a repeated column pair across blocks would give a monochromatic box.

For a block of size d, six times d is at most the number of its pairs plus 21, with equality exactly at sizes six and seven. The sum of these inequalities and the bound of 741 available pairs force equality in every block. There are twenty size-six blocks and twenty-one size-seven blocks, and every pair of columns lies in exactly one block.

At each column the size-six and size-seven blocks through it partition the other 38 columns into sets of five and six, respectively. The only nonnegative counts are four sets of five and three sets of six. Counting incidences with the size-seven blocks by columns gives 117. Counting by layers gives 147. Thus every coloring has a monochromatic box, so N(3,39) is at most 40.

## References

- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.claim`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.result`
