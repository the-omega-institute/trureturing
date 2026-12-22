# Five-core residual candidate obstruction

## Abstract

Every candidate in the five-core residual cover satisfies the strict native score inequality needed for Mostafa's sharp bicyclic bound.

**Definition 1.1 (A five-core candidate violating strictness).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The obstruction is a subdivision code c with five core vertices and six core edges that satisfies Candidate, belongs to residualCoreCover 5, and violates 4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c.

**Theorem 1.2 (The five-core obstruction is impossible).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The orbit cover gives a connected candidate representative isomorphic to the proposed code. The exact orbit keys are the ordered concatenation of the eleven blocks, which contain all 150 original rows. Each row checks adjacency, geodesic multiplicities, scaled scores, and the strict margin for that representative.

The isomorphism preserves the vertex cardinality and both native pair counts, so the strict margin holds for the proposed code as well. For a given candidate and its residual-cover membership, assuming failure of the strict inequality would construct the refuted obstruction. This recovers the strict inequality in the five-core branch of the original cover check.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.result`
