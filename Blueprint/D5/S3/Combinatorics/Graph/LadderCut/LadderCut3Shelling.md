# Shelling the three-cut complexes of circular and Möbius ladders

## Abstract

An explicit pure shelling of rank 2n − 3 for the three-cut complexes of circular and Möbius ladders at every n ≥ 5.

**Theorem 1.1 (The three-cut complex is pure shellable of rank 2n − 3 for both seams).**

$$\forall n \in \mathbb{N},\ \forall t \in {\{0,1\}},\ 5\leq n \Rightarrow \operatorname{IsPureShellableOfRank}(\Delta_{3}(G_{n}^{t}), 2n-3)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling.sourceCut3_shellable` (`✓ std3`). ∎

*Resolves.* `Problems/agarwal-basak-dubey-ghosh-ladder-cut3-shellability` (proved) by `D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling.sourceCut3_shellable`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"agarwal-basak-dubey-ghosh-ladder-cut3-shellability","declaration_gid":"D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling.sourceCut3_shellable","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Anshu Agarwal; Biplab Basak; Utkarsh Dubey; Debolina Ghosh (2026). *The k-cut complexes of circular and Möbius ladders*. DOI: [10.48550/arXiv.2612.16996](https://doi.org/10.48550/arXiv.2612.16996). URL: <https://arxiv.org/abs/2612.16996v1>.

*Commentary.*

This is the k = 3 case of Question 9.3. The Boolean seam parameter is false for the circular ladder (t = 0) and true for the Möbius ladder (t = 1). The result holds for both seams at every n ≥ 5, regardless of bipartiteness. Delivery issue #43649.

The vertices are the two physical rows a and b in columns 0 through n − 1. The facets are complements of triples that induce a disconnected subgraph. On three vertices this means that the triple induces at most one edge. The Lean model records the nonempty subfaces. Pure shellability of rank 2n − 3 gives a nonempty finite enumeration of all facets with exactly 2n − 3 vertices each.

Order the vertices a₀, a₁, …, aₙ₋₁, bₙ₋₁, …, b₀. Group triples by their least vertex u and order these blocks by u. Within each block, rank the two remaining vertices by putting nonneighbors of u first and neighbors second, using the vertex order to break ties. In the block u = a₁, put the seam neighbor q of a₀ ahead of both groups. Sort each pair by this rank and compare the sorted pairs lexicographically.

The seam neighbor q is aₙ₋₁ in the circular ladder and bₙ₋₁ in the Möbius ladder. Move the single triple E = {a₁, b₀, q} to the end of the entire order. This triple is the independent neighborhood of a₀. The promotion of q supplies exchanges within the a₁ block, where q misses both later neighbors of a₁. Taking complements in the resulting order enumerates each facet once.

For every i < j, the order gives an index ℓ < j and a vertex w ∈ Fⱼ ∖ Fᵢ such that Fⱼ ∖ Fℓ = {w}. Thus Fⱼ ∩ Fℓ is the ridge Fⱼ ∖ {w} and contains Fᵢ ∩ Fⱼ. This is the pure shelling criterion because every face of Fⱼ in the earlier union is contained in a ridge of Fⱼ in that union.

On deleted triples S before T, the exchange finds U before T and w ∈ S ∖ T with U ∖ T = {w}. The proof handles ordinary triples in different minimum-vertex blocks, ordinary triples in the same block, and the final triple E. In the final case, an admissible earlier triple has a vertex outside E and different from a₀. Only a₀ is adjacent to all of E, so that vertex misses a member of E and admits a replacement that stays earlier.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling.sourceCut3_shellable`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows](BipartiteLadderRows.md)
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Order](LadderCut3Order.md)
