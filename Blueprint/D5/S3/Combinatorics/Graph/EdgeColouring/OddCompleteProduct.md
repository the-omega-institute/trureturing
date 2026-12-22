# Exact AVD total palette for odd complete products

## Abstract

The necessary palette size for the direct product of two odd complete graphs is attained.

**Definition 1.1 (Complete graph direct product).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.completeProduct`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.completeProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two vertices in the product are adjacent exactly when they differ in both coordinates.

**Theorem 1.2 (Sharp palette threshold).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.avd_odd_complete_product_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.avd_odd_complete_product_iff` (`✓ std3`). ∎

*Resolves.* `Problems/kamat-kola-2026-odd-complete-direct-product` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.avd_odd_complete_product_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kamat-kola-2026-odd-complete-direct-product","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.avd_odd_complete_product_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vandita Narayan Kamat, Srinivasa Rao Kola (2026). *A Note on Adjacent Vertex Distinguishing Total Colorings of Direct and Skew Products of Graphs*. DOI: [10.48550/arXiv.2612.35150](https://doi.org/10.48550/arXiv.2612.35150). URL: <https://arxiv.org/abs/2612.35150v1>.

*Commentary.*

For positive odd orders m and n, an adjacent-vertex-distinguishing total coloring with k colors exists exactly when k is at least one if either order is one, and at least (m−1)(n−1)+2 otherwise. The non-singleton lower bound follows from two adjacent vertices of equal degree. For the upper bound the factors may be swapped to place an order of at least five in the columns. The three-by-three product uses its separately verified six-color construction. This answers the odd complete-factor question in Section 4, page 7 of Kamat and Kola.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.avd_odd_complete_product_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.completeProduct`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Palette](K3DirectProduct/Palette.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductPalette](OddDirectProductPalette.md)
