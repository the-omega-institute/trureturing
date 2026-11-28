# Intrinsic recognition of hyperrook placements

## Abstract

A two-face binary array belongs to the simultaneous permutation orbit precisely when its two faces satisfy rook occupancy and the labeled row arcs form a spanning directed path. Acyclicity and a single full-rank test give equivalent criteria.

**Definition 1.1 (Interpreting a binary face).**

$$\forall k \in \mathbb{N},\; \forall K \in \operatorname{Type},\; [\operatorname{Zero}\left(K\right)] [\operatorname{One}\left(K\right)], \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(k + 1\right), \operatorname{Fin}\left(k\right), \operatorname{Bool}\right),\; \forall r \in \operatorname{Fin}\left(k + 1\right),\; \forall j \in \operatorname{Fin}\left(k\right),\; \operatorname{FaceMatrix}\left(K, A\right)\left(r, j\right) = \begin{cases}1&A\left(r, j\right) = \operatorname{true}\\0&A\left(r, j\right) = \operatorname{false}\end{cases}$$

*Formalization.* `D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.FaceMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The conversion keeps the row and column indices and interprets true as one and false as zero in the target type.

**Definition 1.2 (A spanning path with its column labels).**

$$\forall k \in \mathbb{N},\; \forall T \in \operatorname{BinaryFaces}\left(k\right),\; \operatorname{LabeledPath}\left(T\right) \Leftrightarrow (\exists p \in \operatorname{Equiv}\left(\operatorname{Fin}\left(k + 1\right), \operatorname{Fin}\left(k + 1\right)\right),\; \exists q \in \operatorname{Equiv}\left(\operatorname{Fin}\left(k\right), \operatorname{Fin}\left(k\right)\right),\; \forall j \in \operatorname{Fin}\left(k\right),\; T.1\left(p\left(\operatorname{castSucc}\left(j\right)\right), q\left(j\right)\right) = \operatorname{true} \land T.2\left(p\left(\operatorname{succ}\left(j\right)\right), q\left(j\right)\right) = \operatorname{true})$$

*Formalization.* `D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.LabeledPath` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The row bijection lists every row in path order. The label bijection lists every original column in that order. At step j, castSucc and succ give the consecutive row indices j and j + 1 in Fin(k + 1).

**Theorem 1.3 (The permutation orbit, row path and incidence rank).**

$$\forall k \in \mathbb{N},\; \forall K \in \operatorname{Type},\; \forall inst \in \operatorname{Field}\left(K\right),\; \forall T \in \operatorname{BinaryFaces}\left(k\right),\; (\operatorname{MatrixOrbit}\left(K, T\right) \Leftrightarrow \left(\operatorname{Occupied}\left(T.1\right) \land \left(\operatorname{Occupied}\left(T.2\right) \land (\forall r \in \operatorname{Fin}\left(k + 1\right),\; \neg \operatorname{TransGen}\left((\operatorname{Edge}\left(T\right)), r, r\right))\right)\right)) \land \left((\operatorname{MatrixOrbit}\left(K, T\right) \Leftrightarrow \left(\operatorname{Occupied}\left(T.1\right) \land \left(\operatorname{Occupied}\left(T.2\right) \land (\operatorname{LabeledPath}\left(T\right))\right)\right)) \land (\operatorname{MatrixOrbit}\left(K, T\right) \Leftrightarrow \left(\operatorname{Occupied}\left(T.1\right) \land \left(\operatorname{Occupied}\left(T.2\right) \land (\operatorname{rank}\left((\operatorname{FaceMatrix}\left(K, T.1\right) - \operatorname{FaceMatrix}\left(K, T.2\right))\right) = k)\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.result` (`✓ std3`). ∎

*Resolves.* `Problems/koprowski-lewis-hyperrook-recognition` (proved) by `D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"koprowski-lewis-hyperrook-recognition","declaration_gid":"D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Brandon Koprowski, Joel Brewster Lewis (2026). *Enumeration of Nondegenerate 2 x (k+1) x k Hypermatrices*. DOI: [10.48550/arXiv.2602.22129](https://doi.org/10.48550/arXiv.2602.22129). URL: <https://arxiv.org/abs/2602.22129v1>.

*Commentary.*

A binary face has rows Fin(k + 1) and columns Fin(k). Occupied means exactly one true entry per column and at most one per row. For each column, Edge goes from the row of its front entry to the row of its back entry. The same-row case is a loop, and TransGen counts it as a nonempty cycle.

The standard front and back columns occupy rows j.castSucc and j.succ. The matrix action on both faces is left multiplication by the row permutation matrix and right multiplication by the transpose of the column permutation matrix. With m at row r and column j equal to one precisely when r is the image of j, the occupied cells move to rows σ(j.castSucc) and σ(j.succ) in column τ(j). This is the action in Definition 4.2 and Lemma 4.7 of the arXiv edition.

Each occupied row supplies at most one incoming and one outgoing arc. The front face omits one row, so under acyclicity the endpoint equivalence shows that the row graph has one component. Its consecutive row order exhausts the carrier. The label of each consecutive arc is determined by its front cell, and these labels exhaust the original columns. The resulting row and column bijections reconstruct both faces entry by entry.

The transpose of the face difference takes a row function x to the function assigning x(a(j)) − x(b(j)) to column j. Its kernel is the space of functions on weak components, so rank-nullity gives full column rank exactly when there is one component. A vertex on a cycle cannot lie in the same component as the row without an outgoing arc. Reachability back to that vertex is preserved across each arc by uniqueness of the outgoing neighbor.

The field is arbitrary, including characteristic two. The same theorem includes the empty-column case with a single row, a spanning path of length zero and rank zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.FaceMatrix`
- Truth anchor: `D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.LabeledPath`
- Truth anchor: `D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.result`
- Dependency: [D5/S3/Combinatorics/Graph/LinearForests/DirectedForestPathOrder](../Graph/LinearForests/DirectedForestPathOrder.md)
