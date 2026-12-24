# Fragments of minimum vertex separators

## Abstract

Minimum vertex separators give fragments whose smallest members are permuted by graph automorphisms.

The external boundary of a vertex set consists of its neighbors outside the set. The opposite side omits the set and its boundary. A fragment has two nonempty sides and an external boundary of minimum separator size. An atom minimizes the size of the fragment itself. The boundary arguments follow Lemmas 12–14 and Corollary 15 of Bašić and Potočnik. The atom results draw on Watkins's Theorem 1 and Lemma 3.5 and Mader's Satz 1 and Korollar 1, with Mader's 1970 Lemma 1 as a parallel reference.

**Lemma 1.1 (Submodularity of the boundary).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{DecidableAdjacency}\left(G\right)) \Rightarrow (\forall A \in \operatorname{Finset}\left(V\right),\; \forall B \in \operatorname{Finset}\left(V\right),\; \operatorname{card}\left(\operatorname{boundary}\left(G, \operatorname{Inter}\left(A, B\right)\right)\right) + \operatorname{card}\left(\operatorname{boundary}\left(G, \operatorname{Union}\left(A, B\right)\right)\right) \le \operatorname{card}\left(\operatorname{boundary}\left(G, A\right)\right) + \operatorname{card}\left(\operatorname{boundary}\left(G, B\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.boundary_submodular` (`✓ std3`). ∎

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Bašić and Potočnik's Lemma 13 cites Jackson and Jordán's Proposition 2.2. Closed neighborhoods preserve unions and send intersections into intersections. Subtract the cardinalities of the sets to obtain the inequality.

**Lemma 1.2 (The boundary separates the two sides).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{DecidableAdjacency}\left(G\right)) \Rightarrow (\forall A \in \operatorname{Finset}\left(V\right),\; (\operatorname{Nonempty}\left(A\right) \land \operatorname{Nonempty}\left(\operatorname{opposite}\left(G, A\right)\right)) \Rightarrow (\operatorname{Separates}\left(G, \operatorname{boundary}\left(G, A\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.boundary_separates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

In the graph induced on the surviving vertices, the first side is closed under adjacency. A walk from that side therefore cannot reach the opposite side.

**Lemma 1.3 (An atom exists below the common degree).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{DecidableAdjacency}\left(G\right)) \Rightarrow (\forall d \in Nat,\; (\left(\forall v \in V,\; \operatorname{degree}\left(G, v\right) = d\right) \land \left(\operatorname{Nonempty}\left(V\right) \land \operatorname{vertexConnectivity}\left(G\right) < d\right)) \Rightarrow (\exists A \in \operatorname{Finset}\left(V\right),\; \operatorname{IsAtom}\left(G, A\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.exists_atom_of_vertexConnectivity_lt_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

The separator convention allows at most one surviving vertex. A deletion of that kind uses at least the common degree in vertices. Below the degree, use minimum cut attainment and take the component of one of two surviving unreachable vertices using CutReach. The component gives a fragment, and minimizing fragment size gives an atom.

**Lemma 1.4 (The opposite side has the same boundary).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{DecidableAdjacency}\left(G\right)) \Rightarrow (\forall A \in \operatorname{Finset}\left(V\right),\; (\operatorname{IsFragment}\left(G, A\right)) \Rightarrow (\operatorname{IsFragment}\left(G, \operatorname{opposite}\left(G, A\right)\right) \land \operatorname{boundary}\left(G, \operatorname{opposite}\left(G, A\right)\right) = \operatorname{boundary}\left(G, A\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.opposite_fragment` (`✓ std3`). ∎

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

The opposite side has no edges into the original side. Its boundary is contained in the original boundary and minimality of the cut makes the two boundaries equal.

**Lemma 1.5 (An atom meeting a fragment is contained in it).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{DecidableAdjacency}\left(G\right)) \Rightarrow (\forall A \in \operatorname{Finset}\left(V\right),\; \forall F \in \operatorname{Finset}\left(V\right),\; (\operatorname{IsAtom}\left(G, A\right) \land \left(\operatorname{IsFragment}\left(G, F\right) \land \operatorname{Nonempty}\left(\operatorname{Inter}\left(A, F\right)\right)\right)) \Rightarrow (\operatorname{Subset}\left(A, F\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.subset_of_inter_nonempty` (`✓ std3`). ∎

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Submodularity bounds the boundary of the intersection. If the union had an empty opposite side, the size of the opposite fragment would instead force the union boundary to be too large. The intersection is a fragment and minimality forces containment.

**Lemma 1.6 (Intersecting atoms coincide).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{DecidableAdjacency}\left(G\right)) \Rightarrow (\forall A \in \operatorname{Finset}\left(V\right),\; \forall B \in \operatorname{Finset}\left(V\right),\; (\operatorname{IsAtom}\left(G, A\right) \land \left(\operatorname{IsAtom}\left(G, B\right) \land \operatorname{Nonempty}\left(\operatorname{Inter}\left(A, B\right)\right)\right)) \Rightarrow (A = B)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.eq_of_inter_nonempty` (`✓ std3`). ∎

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Containment and equality of atom sizes give equality.

**Lemma 1.7 (An atom meeting a boundary lies in it).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{DecidableAdjacency}\left(G\right)) \Rightarrow (\forall A \in \operatorname{Finset}\left(V\right),\; \forall F \in \operatorname{Finset}\left(V\right),\; \forall v \in V,\; (\operatorname{IsAtom}\left(G, A\right) \land \left(\operatorname{IsFragment}\left(G, F\right) \land \left(\operatorname{Mem}\left(v, A\right) \land \operatorname{Mem}\left(v, \operatorname{boundary}\left(G, F\right)\right)\right)\right)) \Rightarrow (\operatorname{Subset}\left(A, \operatorname{boundary}\left(G, F\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.subset_boundary_of_mem` (`✓ std3`). ∎

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

An atom meeting either side of a fragment would be contained in that side, away from the boundary.

**Lemma 1.8 (Automorphisms preserve atoms).**

$$\forall V \in Type,\; (\operatorname{Fintype}\left(V\right) \land \operatorname{DecidableEq}\left(V\right)) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{DecidableAdjacency}\left(G\right)) \Rightarrow (\forall A \in \operatorname{Finset}\left(V\right),\; \forall phi \in \operatorname{Aut}\left(G\right),\; (\operatorname{IsAtom}\left(G, A\right)) \Rightarrow (\operatorname{IsAtom}\left(G, \operatorname{image}\left(phi, A\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.map` (`✓ std3`). ∎

*Citation.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

A graph automorphism carries external boundaries and opposite sides to their images. The inverse preserves the size comparison with all fragments.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.boundary_separates`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.boundary_submodular`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.eq_of_inter_nonempty`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.exists_atom_of_vertexConnectivity_lt_degree`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.map`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.opposite_fragment`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.subset_boundary_of_mem`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.subset_of_inter_nonempty`
- Dependency: [D5/S3/Combinatorics/Graph/Brooks/Cuts](../Brooks/Cuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/Connectivity](../MutualVisibility/Connectivity.md)
