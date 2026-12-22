# The three-row complete graph direct product

## Abstract

The three-row direct product has constant degree and an offset decomposition.

**Definition 1.1 (Product adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On Fin 3 × ZMod n, two vertices are adjacent exactly when both coordinates differ.

**Theorem 1.2 (Degree).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive n, there are two other rows and n−1 other columns. Each vertex therefore has degree 2(n−1).

**Definition 1.3 (Column offset).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.edgeOffset`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.edgeOffset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For distinct rows, the offset is the higher row's column minus the lower row's column. It is zero on equal rows. Swapping the two endpoints preserves the offset.

**Definition 1.4 (Offset factor).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.factorGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.factorGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each factor retains exactly the product edges of its specified offset.

**Theorem 1.5 (Exact offset factorization).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct_edge_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct_edge_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every edge belongs to exactly one nonzero offset factor. Its endpoints differ in column, so their oriented column difference is nonzero.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct_degree`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.directProduct_edge_factorization`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.edgeOffset`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.factorGraph`
