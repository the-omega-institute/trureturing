# Lin–Pierson Question 4.3.6

## Abstract

Fixed-source spanning exists at orders eight and nine and is impossible from order ten.

**Theorem 1.1 (Fixed-source spanning at orders eight through eleven).**

$$(\exists G : \operatorname{LoopedGraph}\left(\operatorname{Fin}\left(8\right)\right), \operatorname{HasSpanningFamily}\left(G\right)) \land (\exists G : \operatorname{LoopedGraph}\left(\operatorname{Fin}\left(9\right)\right), \operatorname{HasSpanningFamily}\left(G\right)) \land (\forall n : \mathbb{N}, G : \operatorname{LoopedGraph}\left(\operatorname{Fin}\left(n\right)\right), 10 \le n \longrightarrow \neg \operatorname{HasSpanningFamily}\left(G\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.result` (`✓ std3`). ∎

*Resolves.* `Problems/lin-pierson-2025-fixed-source-h-chromatic-bases` (proved) by `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-pierson-2025-fixed-source-h-chromatic-bases","declaration_gid":"D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Question 4.3.6 asks for one source and a partition-indexed family of targets at each order from eight through eleven. The source and each target have the same order, with symmetric adjacency and permitted loops.

At orders eight and nine a disjoint edge and a complete bipartite component give the sources below. The two-block obstruction rules out every source at orders ten and eleven and at every larger order.

**Theorem 1.2 (Order eight).**

$$\operatorname{HasSpanningFamily}\left(\operatorname{bipartiteSource}\left(3\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.hasSpanningFamily_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

The source has a disjoint edge and a complete bipartite component with three vertices on one side. The loop-permitted targets have the same order as the source.

**Theorem 1.3 (Order nine).**

$$\operatorname{HasSpanningFamily}\left(\operatorname{bipartiteSource}\left(4\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.hasSpanningFamily_nine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

The source has a disjoint edge and a complete bipartite component with three vertices on one side. The loop-permitted targets have the same order as the source.

For each target, choose the ordered image of the source edge and the ordered images of the three vertices on one side of the bipartite component. Each remaining vertex maps into the intersection of those three target neighborhoods. The neighborhoods include diagonal adjacency where the target has a loop.

The counts use the multiset of nonempty fiber sizes and one column for every partition of the order. Order the blocks by partition length and by the number of target vertices incident to an edge or loop. A map cannot use an isolated target vertex, so the blocks above the diagonal vanish. On the diagonal, the count uses precisely the maps onto the active target vertices.

The diagonal counts agree with the corresponding blocks of the tabulated matrices. A verified left-inverse product modulo 101 gives a nonzero determinant for each tabulated matrix. The actual fiber-count matrices have the same determinants by block triangularity. The exact H-chromatic coefficient scaling then transfers spanning to the labeling polynomials.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.hasSpanningFamily_eight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.hasSpanningFamily_nine`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.result`
- Dependency: [D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource](../LinPiersonFixedSource.md)
- Dependency: [D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/TwoBlockObstruction](TwoBlockObstruction.md)
