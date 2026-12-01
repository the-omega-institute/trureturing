# Łuczak–Polcyn–Reiher Conjecture 5.3

## Abstract

A finite maximal triangle-free graph satisfies D₃ and fails D₄.

**Definition 1.1 (Property Dₖ).**

Lean statement: `D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.HasD`

*Formalization.* `D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.HasD` (`✓ std3`).

*Citation.* Tomasz Łuczak, Joanna Polcyn and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/pdf/2406.10745v1>.

*Commentary.*

For every positive integer m at most k and every sequence of 3m vertices, some vertex is adjacent to at least m + 1 positions of the sequence. Each occurrence of a repeated vertex is counted separately.

**Theorem 1.2 (A finite maximal triangle-free graph with D₃ and without D₄).**

Lean statement: `D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.luczak_polcyn_reiher_conjecture_5_3`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.luczak_polcyn_reiher_conjecture_5_3` (`✓ std3`). ∎

*Resolves.* `Problems/luczak-polcyn-reiher-2024-d3-d4` (proved) by `D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.luczak_polcyn_reiher_conjecture_5_3`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"luczak-polcyn-reiher-2024-d3-d4","declaration_gid":"D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.luczak_polcyn_reiher_conjecture_5_3","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tomasz Łuczak, Joanna Polcyn and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/pdf/2406.10745v1>.

*Commentary.*

The graph has sixteen four-bit labels. An edge flips exactly one bit or all four bits. Every vertex has degree five. Adjacent pairs have no common neighbor and distinct nonadjacent pairs have two. Thus the graph is triangle-free and adding any edge creates a triangle.

Let c record the multiplicities of a sequence of length 3m, and let b be its vector of neighbor counts. If all entries of b are at most m, their sum is 15m and their squared sum is at most 15m². The weighted ordered edge sum is at most 3m². The common-neighbor identity bounds the sum of squared multiplicities above by m², and integrality bounds it below by 3m.

The bounds exclude m = 1 and m = 2. For m = 3 equality forces the weighted ordered edge sum to be 27. The sum is even because each unordered edge contributes twice. For m = 4 list the twelve labels whose low two bits differ from 00. Each vertex has a neighbor among the four omitted labels and hence sees at most four positions in this list.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.HasD`
- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.luczak_polcyn_reiher_conjecture_5_3`
