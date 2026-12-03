# Least abelian Cayley host of a square grid

## Abstract

For a square grid of side at least three, the least abelian Cayley host order is the vertex count plus twice the side length.

**Definition 1.1 (Cyclic host order).**

$$\forall r \in \mathbb{N},\; \operatorname{hostOrder}\left(r\right) = r(r + 2)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.hostOrder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The order equals the vertex count plus twice the side length.

**Theorem 1.2 (Exact order and cyclic attainment).**

$$\forall r \in \mathbb{N},\; 3 \le r \Rightarrow (\exists S \in \operatorname{Set}\left(\operatorname{ZMod}\left(r(r + 2)\right)\right),\; \operatorname{Admissible}\left(\operatorname{ZMod}\left(r(r + 2)\right), S\right) \land \operatorname{IndEmb}\left(r, \operatorname{ZMod}\left(r(r + 2)\right), S\right) \land \operatorname{card}\left(\operatorname{ZMod}\left(r(r + 2)\right)\right) = r(r + 2)) \land (\forall A \in Type,\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Finite}\left(A\right)] \forall S \in \operatorname{Set}\left(A\right),\; \operatorname{Admissible}\left(A, S\right) \Rightarrow \operatorname{IndEmb}\left(r, A, S\right) \Rightarrow r(r + 2) \le \operatorname{card}\left(A\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.result` (`✓ std3`). ∎

*Resolves.* `Problems/fokam-souop-bitjoka-2026-square-grid-abelian-cayley` (proved) by `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fokam-souop-bitjoka-2026-square-grid-abelian-cayley","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Minimum abelian Cayley hosts: complete multipartite graphs, double stars, and a lower bound for the tree problem of Babai and Sós*. DOI: [10.48550/arXiv.2611.38607](https://doi.org/10.48550/arXiv.2611.38607). URL: <https://arxiv.org/abs/2611.38607v1>.

*Commentary.*

Admissible means that the connection set omits zero and is closed under negation. IndEmb means that an injection from the Cartesian square of the path on r vertices preserves and reflects adjacency in the Cayley graph defined by that set. The universal bound includes all finite additive commutative groups.

Fokam Souop and Bitjoka give the cyclic construction in Proposition 4.4 for every side at least three and report the exact orders of fifteen and twenty-four at sides three and four, respectively. The new universal lower bound settles the remaining sides at least five.

For degree-four hosts at sides at least four, the grid labels are affine. Inducedness excludes all nonzero kernel relations in the closed coordinate box except the possible corners. A square of labels or a tilted rectangle gives the bound. At sides at least five, the degree inequality leaves one higher-degree case below the proposed minimum, side five at order 34 and degree five. A checked search rules out that case. At side four, handshaking excludes the only higher-degree candidate below order 24. Another checked search establishes the reported side-three lower bound. The cyclic witness uses row-major labels with a stride one greater than the side length and uses signed steps of size one and the stride.

Side three admits a non-affine induced embedding in the four-dimensional cube, the Cayley graph of (Z/2Z)^4 with the four unit vectors as steps. Take the product of two induced paths 00, 10, 11 in the two coordinate squares. The nine labels are distinct, and adjacency is exactly a one-bit difference. A constant first-coordinate increment would make the labels at (0,0) and (2,0) equal because every group element doubles to zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.hostOrder`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.result`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridAffine](SquareGridAffine.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts](SquareGridSmallHosts.md)
