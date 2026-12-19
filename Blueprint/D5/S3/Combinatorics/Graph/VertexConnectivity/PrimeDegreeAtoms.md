# Atoms in graphs of prime degree

## Abstract

In finite connected regular graphs of prime degree with at most two edge orbits, atoms partition the vertices when connectivity is below the degree.

**Definition 1.1 (Cover by two edge representatives).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.EdgeOrbitCover`

*Formalization.* `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.EdgeOrbitCover` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

A pair of unordered edges covers the edge set when each edge is the image of one representative under an automorphism of the whole graph. The two representatives may coincide.

**Theorem 1.2 (Atoms cover the vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.atom_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.atom_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Let a finite connected simple graph have prime common degree, at most two unordered edge orbits and vertex connectivity below its degree. Every vertex belongs to an atom. Otherwise connectedness gives an edge between the union of the atoms and its complement. There is an internal atom edge because each atom vertex has degree larger than the size of its boundary. The orbit of that internal edge is disjoint from the orbit of the crossing edge. Every edge at an uncovered vertex therefore joins it to an atom. Automorphisms fixing the uncovered vertex make its nonempty neighbor intersections with the atoms equally large. Each has at least two vertices by atom minimality and misses a neighbor on the opposite side of the fragment. Its size would be a proper divisor greater than one of the prime degree. This is the repository's direct proof of atom coverage. In Bašić and Potočnik's Theorem 2 (arXiv:2612.18646v1), the vertex-intransitive case requires connectivity at least the least prime divisor of the degree. At prime degree, connectivity below the degree therefore forces vertex transitivity. An atom exists below the degree, and its automorphic images then cover the vertices.

**Lemma 1.3 (Connectivity factors through the atom boundary).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.vertexConnectivity_eq_boundaryAtoms_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.vertexConnectivity_eq_boundaryAtoms_mul` (`✓ std3`). ∎

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Assume atoms cover the vertices. Each vertex in the boundary of an atom belongs to a unique atom wholly contained in that boundary. All atoms have the same size, so the size of the boundary, which equals the vertex connectivity, is the number of boundary atoms times the atom size. This formalizes the boundary count in the proof of Claim 3(ii), in Case II of Theorem 2. The Lean statement isolates that count for any finite simple graph whose atoms cover its vertices.

**Lemma 1.4 (A nonempty atom boundary contains at least two atoms).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.one_lt_card_boundaryAtoms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.one_lt_card_boundaryAtoms` (`✓ std3`). ∎

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Under the same covering hypothesis, suppose the nonempty boundary of an atom A is a single atom B. The boundary of B contains all of A and a vertex on the opposite side of A, since the two fragment sides have the same boundary. This makes the boundary of B larger than A, although its size is the vertex connectivity and equals the size of B and hence of A. This is the argument for at least two boundary atoms in the proof of Claim 3(ii), stated here for a covered graph with a nonempty atom boundary.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.EdgeOrbitCover`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.atom_cover`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.one_lt_card_boundaryAtoms`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.vertexConnectivity_eq_boundaryAtoms_mul`
- Dependency: [D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments](Fragments.md)
