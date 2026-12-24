# Layered oriented incidence

## Abstract

Induced oriented copies and incident transversals in layered hosts.

**Definition 1.1 (Simple oriented graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.OrientedGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.OrientedGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

The carrier is a type V with a Mathlib Digraph adjacency relation and a proof of asymmetry. This excludes loops and opposite arcs. A binary relation has at most one arc for each ordered pair.

**Definition 1.2 (Induced copies).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.InducedCopies`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.InducedCopies` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

A copy is a finite set S of host vertices with a relation isomorphism from the pattern to the adjacency relation restricted to S. Its existence is a proposition. Every qualifying vertex set is counted once, including for cyclic rotations.

**Definition 1.3 (Induced-copy degree).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.copyDegree`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.copyDegree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

For a finite host the degree is the natural cardinality of the subtype of induced copies that contain the designated vertex.

**Definition 1.4 (Consistently directed patterns).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.pattern`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.pattern` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

For n at least three the vertex type is Fin n. The Boolean c selects forward successor arcs for false, and adds the unique last-to-first arc for true.

**Definition 1.5 (Layer vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

For each layer i of a finite ordered sequence, its vertices are indexed by Fin (w i). The host carrier is their dependent disjoint union.

**Definition 1.6 (Forward transitions).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Transition`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Transition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

Each consecutive pair of layers has a Boolean adjacency matrix, with arbitrary layer widths.

**Definition 1.7 (Layered oriented host).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.host`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.host` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

Forward arcs are present exactly at true matrix entries. For the cyclic pattern every last-to-first arc is included. The condition n at least three ensures asymmetry.

**Definition 1.8 (Valid transversals).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Transversal`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Transversal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

A tuple selects one vertex from every layer and satisfies every forward Boolean transition.

**Definition 1.9 (Incidence equivalence).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.incidentEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.incidentEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

For either pattern, valid transversals through the designated layer vertex are equivalent to induced-copy vertex sets containing it. A relation isomorphism implies a bijective layer map, and each valid transversal determines one induced set. Restriction of this bijection to the vertex incidence gives the equivalence for arbitrary widths and transitions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.InducedCopies`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.OrientedGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Transition`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Transversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.copyDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.host`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.incidentEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence.pattern`
