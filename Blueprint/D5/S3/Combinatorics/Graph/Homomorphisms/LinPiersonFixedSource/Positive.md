# Fixed-source spanning families at orders eight and nine

## Abstract

A disjoint edge and complete bipartite graph supply spanning families at orders eight and nine.

**Theorem 1.1 (Order eight).**

$$\operatorname{HasSpanningFamily}\left(\operatorname{bipartiteSource}\left(3\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.hasSpanningFamily_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

The source has a disjoint edge and a complete bipartite component with three vertices on one side. The loop-permitted targets have the same order as the source.

**Theorem 1.2 (Order nine).**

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
- Dependency: [D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource](../LinPiersonFixedSource.md)
