# Connected dominating selections in pendant theta graphs

## Abstract

Both terminals and one complete internal pair characterize connected dominating selections in the pendant theta graph.

**Definition 1.1 (The vertex type).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every natural number n, Vertex n is the disjoint sum of Fin 4 and Fin n × Bool. The left summand labels the two terminals and their pendant leaves. The right summand labels the internal vertices by a path index and a side.

**Definition 1.2 (The first terminal).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.terminalS`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.terminalS` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In Vertex n for any natural n, the first terminal s is the left injection of 0 in Fin 4.

**Definition 1.3 (The second terminal).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.terminalT`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.terminalT` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In Vertex n for any natural n, the second terminal t is the left injection of 1 in Fin 4.

**Definition 1.4 (The leaf at the first terminal).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.leafS`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.leafS` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In Vertex n for any natural n, the pendant leaf at s is the left injection of 2 in Fin 4.

**Definition 1.5 (The leaf at the second terminal).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.leafT`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.leafT` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In Vertex n for any natural n, the pendant leaf at t is the left injection of 3 in Fin 4.

**Definition 1.6 (The internal vertices of a path).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.pathVertex`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.pathVertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any natural n, index i in Fin n and Boolean b, pathVertex i b is the right injection of (i, b) in Vertex n. The false side faces s and the true side faces t.

**Definition 1.7 (The pendant theta graph).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.thetaGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.thetaGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any natural n, thetaGraph n is the simple graph on Vertex n. The edges are s to its leaf, t to its leaf, and, for each i in Fin n, the three successive edges from s through pathVertex i false and pathVertex i true to t. Adjacency allows either orientation of each of these edges.

**Definition 1.8 (Domination by a vertex selection).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.IsDominatingSet`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.IsDominatingSet` (`✓ std3`).

*Citation.* Pingping Shao; Chengye Zhao (2026). *On the Roots of Connected Domination Polynomials*. DOI: [10.48550/arXiv.2609.06569](https://doi.org/10.48550/arXiv.2609.06569). URL: <https://arxiv.org/abs/2609.06569v5>.

*Commentary.*

For any natural n and finite subset S of Vertex n, IsDominatingSet S means that every vertex of thetaGraph n either belongs to S or has a neighbor in S.

**Definition 1.9 (Connected domination).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.IsConnectedDominatingSet`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.IsConnectedDominatingSet` (`✓ std3`).

*Citation.* Pingping Shao; Chengye Zhao (2026). *On the Roots of Connected Domination Polynomials*. DOI: [10.48550/arXiv.2609.06569](https://doi.org/10.48550/arXiv.2609.06569). URL: <https://arxiv.org/abs/2609.06569v5>.

*Commentary.*

For any natural n and finite subset S of Vertex n, IsConnectedDominatingSet S requires that S dominates thetaGraph n and that the subgraph induced on S is nonempty and has a path between every pair of its vertices.

**Theorem 1.10 (Both terminals and a complete internal pair).**

$$\forall (n: \mathbb{N}) (S: \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right)), \operatorname{IsConnectedDominatingSet}\left(S\right) \iff s \in S \land t \in S \land (\exists (i: \operatorname{Fin}\left(n\right)), \operatorname{p}\left(i, false\right) \in S \land \operatorname{p}\left(i, true\right) \in S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.connected_dominating_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pingping Shao; Chengye Zhao (2026). *On the Roots of Connected Domination Polynomials*. DOI: [10.48550/arXiv.2609.06569](https://doi.org/10.48550/arXiv.2609.06569). URL: <https://arxiv.org/abs/2609.06569v5>.

*Commentary.*

Write s and t for the terminals and p for pathVertex. For either pendant leaf, domination selects the leaf or its unique neighbor. If the leaf itself is selected, domination at the opposite leaf guarantees a distinct selected vertex. A path to that vertex must start through the first leaf’s terminal. Thus both terminals belong to S.

Group each terminal with its pendant leaf and the internal vertices facing it. Edges between the two groups are precisely the edges between the two internal vertices of a single path. Reachability between the selected terminals forces such an edge in the induced graph.

Conversely, the two terminals dominate every vertex. Each other selected vertex is adjacent to its terminal, and the complete internal pair connects the terminals. The equivalence includes n = 0, when the existential condition has no witness.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.IsConnectedDominatingSet`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.IsDominatingSet`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.connected_dominating_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.leafS`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.leafT`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.pathVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.terminalS`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.terminalT`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.thetaGraph`
