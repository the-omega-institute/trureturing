# Open twins at the abelian Cayley cut bound

## Abstract

The open-twin quotient classifies finite abelian Cayley hosts at the vertex-deletion cut bound.

Let Y be a finite connected k-regular simple graph with k positive. Delete a vertex x to obtain a connected graph X of maximum degree k. For positive q, write Blow(G,q) for the graph on pairs consisting of a vertex of G and a clone index. Two pairs are adjacent exactly when their base vertices are adjacent.

Theorem 3.1 of the cited paper gives the lower bound for regular hosts and the completion at equality. Its Cayley criterion assumes that the base has no open twins. The two criteria below address the open-twin branch of Section 6 at equality.

**Theorem 1.1 (Completion at equality).**

$$\operatorname{ExtendsToIso}\left(\operatorname{Blow}\left(X, q\right), \operatorname{Blow}\left(Y, q\right), G, f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.completion_at_cut_bound` (`✓ std3`). ∎

*Citation.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Rigidity and complexity of signed states in minimum abelian Cayley hosts*. DOI: [10.48550/arXiv.2612.18350](https://doi.org/10.48550/arXiv.2612.18350). URL: <https://arxiv.org/abs/2612.18350v1>.

*Commentary.*

If a regular graph G of order q times the order of Y contains Blow(X,q) by an induced embedding f, the embedding extends to an isomorphism from Blow(Y,q). The cut count forces the host degree to be kq and the complement to be independent. Each original row of adjacencies then has the same cardinality on both sides. The rows above neighbors of x meet the entire complement, and the other rows avoid it.

**Theorem 1.2 (Criterion for a specified Cayley presentation).**

$$\operatorname{IndEmb}\left(\operatorname{Blow}\left(X, q\right), \operatorname{Cay}\left(A, S\right)\right) \Leftrightarrow \left(\left(\exists t \in \mathbb{N},\; \operatorname{UniformClassSize}\left(Y, t\right) \land \operatorname{card}\left(H\right) = tq\right) \land \left(\operatorname{Iso}\left(Q, \operatorname{Cay}\left(\operatorname{Quot}\left(A, H\right), T\right)\right) \land \operatorname{Preimage}\left(pi, T\right) = S\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.fixed_group_criterion` (`✓ std3`). ∎

*Resolves.* `Problems/fokam-souop-bitjoka-2026-open-twin-cut-bound` (proved) by `D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.fixed_group_criterion` and `D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.exists_host_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fokam-souop-bitjoka-2026-open-twin-cut-bound","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.fixed_group_criterion","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fokam-souop-bitjoka-2026-open-twin-cut-bound","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.exists_host_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Rigidity and complexity of signed states in minimum abelian Cayley hosts*. DOI: [10.48550/arXiv.2612.18350](https://doi.org/10.48550/arXiv.2612.18350). URL: <https://arxiv.org/abs/2612.18350v1>.

*Commentary.*

The finite abelian group A has order q times the order of Y. Its connection set S omits zero and is closed under negation. H is the subgroup of translations preserving S, pi is the quotient map, T is the image of S, and Q is the graph on classes of vertices with equal open neighborhoods in Y. UniformClassSize(Y,t) means every such class contains exactly t vertices. In additive notation the neighborhood of a Cayley vertex a is a + S, so neighborhoods agree precisely within each H-coset. A class from Y contributes tq vertices in Blow(Y,q). H-invariance makes S the full preimage of T. To prove sufficiency, lift the quotient isomorphism by bijections from the blown-up classes to their corresponding cosets.

**Theorem 1.3 (Attainment of the cut bound).**

$$\operatorname{AbelianHostAtOrder}\left(\operatorname{Blow}\left(X, q\right), q\operatorname{card}\left(V\right)\right) \Leftrightarrow \left(\exists t \in \mathbb{N},\; \operatorname{UniformClassSize}\left(Y, t\right) \land \operatorname{AbelianCayley}\left(Q\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.exists_host_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Rigidity and complexity of signed states in minimum abelian Cayley hosts*. DOI: [10.48550/arXiv.2612.18350](https://doi.org/10.48550/arXiv.2612.18350). URL: <https://arxiv.org/abs/2612.18350v1>.

*Commentary.*

V is the vertex set of Y. AbelianHostAtOrder requires a finite abelian group of the indicated order, a symmetric connection set omitting zero, and an induced embedding. AbelianCayley requires a graph isomorphism to a finite abelian Cayley graph with such a connection set. Given a presentation of Q on B, take the group product of B and the cyclic group of order tq and pull the connection set back along the first projection. Each fiber has size tq. The resulting Cayley graph is isomorphic to Blow(Y,q). When t = 1 this gives the open-twin-free case. If the classes have unequal sizes, equality is impossible for every positive q.

The least order above the cut bound and the nonregular-base branch of the published question remain open here.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.completion_at_cut_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.exists_host_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.fixed_group_criterion`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree](SquareGridDegree.md)
- Dependency: [D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors](../TriangleFactors/MagyarMartinTriangleFactors.md)
