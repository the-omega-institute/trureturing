# A degree-13 graph attaining connectivity twelve

## Abstract

A 16-vertex connected 13-regular graph with at most two edge orbits has a 12-vertex cut.

**Definition 1.1 (Joins of two-edge matchings).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin`

*Formalization.* `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

For a natural number t, the vertices are triples in Fin t × Fin 2 × Fin 2 indexing a part, a matching edge in that part, and an endpoint of that edge. Two vertices are adjacent if they lie in different parts or are opposite endpoints of the same matching edge in one part.

**Theorem 1.2 (Degree of a matching join).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Every vertex has degree 4 * t − 3. It has one neighbor in its own part and four in each other part.

**Theorem 1.3 (Connectedness of a matching join).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

For 2 ≤ t, the graph is connected. Vertices in different parts are adjacent, and vertices in the same part can reach each other through another part.

**Theorem 1.4 (Vertex connectivity of a matching join).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_connectivity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_connectivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

For 2 ≤ t, the vertex connectivity is exactly 4 * t − 4. Deleting all but one part leaves two disjoint edges. Any smaller deletion leaves at least five vertices across at least two parts, and the edges between those parts keep the surviving graph connected.

**Theorem 1.5 (Two edge representatives for a matching join).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_edgeOrbitCover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_edgeOrbitCover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Choose distinct parts p₀ and p₁. Every unordered edge is the image under a graph automorphism of the representative matching edge in p₀ or the representative edge joining p₀ and p₁. The automorphisms permute parts, matching edges within each part, and endpoints within each matching edge.

**Definition 1.6 (The join of four two-edge matchings).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

The witness specializes MatchingJoin.matchingJoin to t = 4 and numbers the vertices in Fin 16 by 4 * part + 2 * matching + endpoint. The generic connectivity formula gives vertex connectivity twelve.

Take four parts, each consisting of two disjoint edges, and add every edge between distinct parts. Each vertex has one neighbor in its part and twelve outside it. Distinct parts are completely joined, so the graph is connected. This is the repository's 16-vertex witness for the question of Bašić and Potočnik, arXiv:2612.18646v1, §6.

**Lemma 1.7 (Two edge representatives suffice).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.atMostTwoEdgeOrbits`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.atMostTwoEdgeOrbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Use one matching edge and one edge between distinct parts as representatives. Permuting parts, permuting matching edges inside each part and swapping their endpoints gives graph automorphisms. They carry a representative of the appropriate type to any given unordered edge.

**Lemma 1.8 (A separator of size twelve).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.connectivity_le_twelve`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.connectivity_le_twelve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Delete three whole parts. Four vertices survive, and the two matching edges lie in different connected components. This gives the upper bound of twelve.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.atMostTwoEdgeOrbits`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.connectivity_le_twelve`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_connectivity`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_degree`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.matchingJoin_edgeOrbitCover`
- Dependency: [D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments](Fragments.md)
