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

*Source.* Repository-derived.

*Commentary.*

For positive odd orders m and n, an adjacent-vertex-distinguishing total coloring with k colors exists exactly when k is at least one if either order is one, and at least (m−1)(n−1)+2 otherwise. The non-singleton lower bound follows from two adjacent vertices of equal degree. For the upper bound the factors may be swapped to place an order of at least five in the columns. The three-by-three product uses its separately verified six-color construction.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.avd_odd_complete_product_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.completeProduct`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductPalette](OddDirectProductPalette.md)
