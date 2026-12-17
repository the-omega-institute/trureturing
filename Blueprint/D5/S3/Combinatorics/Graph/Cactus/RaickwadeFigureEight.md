# Raickwade’s figure-eight classification

## Abstract

A figure eight formed by two simple cycles has property (P) exactly when at least one cycle has odd order.

**Definition 1.1 (Two cycles sharing one vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.figureEight`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.figureEight` (`✓ std3`).

*Citation.* Pavankumar Raickwade (2026). *Graph operations preserving property (P)*. DOI: [10.48550/arXiv.2612.24884](https://doi.org/10.48550/arXiv.2612.24884). URL: <https://arxiv.org/abs/2612.24884v1>.

*Commentary.*

For p,q ≥ 3, identify one vertex of the p-cycle with one vertex of the q-cycle. The remaining vertices form two paths, with no edges between them. The common vertex joins the two endpoints of each path. This is the graph in Section 4.2, item (ii) and Figure 13.

**Definition 1.2 (Property (P)).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.HasPropertyP`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.HasPropertyP` (`✓ std3`).

*Citation.* Pavankumar Raickwade (2026). *Graph operations preserving property (P)*. DOI: [10.48550/arXiv.2612.24884](https://doi.org/10.48550/arXiv.2612.24884). URL: <https://arxiv.org/abs/2612.24884v1>.

*Commentary.*

Property (P) requires a single invertible real symmetric matrix A indexed by the vertices. For distinct vertices i and j, A(i,j) is nonzero exactly when ij is an edge. The diagonal of A is free, and every diagonal entry of its inverse is zero.

**Theorem 1.3 (Problem 4.9).**

$$\forall p,q \in \mathbb{N}, 3 \leq p \land 3 \leq q \implies (\operatorname{HasPropertyP}\left(\operatorname{figureEight}\left(p, q\right)\right) \iff \operatorname{Odd}\left(p\right) \lor \operatorname{Odd}\left(q\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.figureEight_hasPropertyP_iff` (`✓ std3`). ∎

*Resolves.* `Problems/raickwade-figure-eight-property-p` (proved) by `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.figureEight_hasPropertyP_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"raickwade-figure-eight-property-p","declaration_gid":"D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.figureEight_hasPropertyP_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pavankumar Raickwade (2026). *Graph operations preserving property (P)*. DOI: [10.48550/arXiv.2612.24884](https://doi.org/10.48550/arXiv.2612.24884). URL: <https://arxiv.org/abs/2612.24884v1>.

*Commentary.*

The central cofactor is the product of the two cut-path determinants. It vanishes because the corresponding entry of the inverse is zero. If both path blocks were singular, a nonzero linear combination of their independent kernel vectors could also kill the row at the common vertex. This would contradict invertibility.

Pivoting on the invertible path block identifies the other inverse block with the inverse of the Schur complement. Its zero entry at the shared vertex kills the correction to the pivot inverse. The pivot path therefore has zero inverse diagonal. The principal minors force its order to be even, so its original cycle is odd.

Conversely, deleting the common vertex of an odd cycle leaves an even path. Choose witnesses for that path and for the other cycle. Couple the path endpoints to the common vertex and adjust its free diagonal entry so the Schur complement equals the cycle witness. This preserves the exact off-diagonal pattern and the zero inverse diagonal. Either cycle can supply the even path.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.HasPropertyP`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.figureEight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.figureEight_hasPropertyP_iff`
- Dependency: [D5/S3/Quantum/FockSpace/ForbiddenNeighbourDeterminant](../../../Quantum/FockSpace/ForbiddenNeighbourDeterminant.md)
