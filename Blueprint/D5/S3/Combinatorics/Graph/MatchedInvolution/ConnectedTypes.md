# Connected types

## Abstract

Ordinary connected nonisolated graph types with bounded edge count admit canonical quotient representatives and invariant edge and vertex weights.

**Theorem 1.1 (Vertices out).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.vertices_out`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.vertices_out` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The number of vertices of the quotient type equals the order of its chosen representative.

**Theorem 1.2 (Edges out).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_out`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_out` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The edge count of the representative agrees with the quotient type's edge count.

**Theorem 1.3 (Local witness out).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.localWitness_out`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.localWitness_out` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An edge-moving involution exists for the quotient type exactly when its representative has one.

**Theorem 1.4 (Edges pos).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Every connected nonisolated type has at least one edge.

**Theorem 1.5 (Edges le).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The edge count of a type is bounded by the defining parameter.

**Theorem 1.6 (Of graph eq iff).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The types of two connected, supported finite graphs with the required edge bounds are equal exactly when the graphs are isomorphic.

**Theorem 1.7 (Of graph eq of iso representative).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph_eq_of_iso_representative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph_eq_of_iso_representative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A graph is assigned the given type when it is isomorphic to that type's representative.

**Definition 1.8 (Connected graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ConnectedGraphs`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ConnectedGraphs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Connected graphs on finite carriers with positive edge count bounded by the given deficit and full support.

**Definition 1.9 (Connected types).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ConnectedTypes`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ConnectedTypes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The quotient of connected graph representatives by ordinary graph isomorphism.

**Definition 1.10 (Of graph).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The connected type of a finite connected supported graph satisfying the edge bound.

**Definition 1.11 (Iso representative).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.isoRepresentative`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.isoRepresentative` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An isomorphism from the input graph to the chosen representative of its type.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ConnectedGraphs`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ConnectedTypes`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_out`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.edges_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.isoRepresentative`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.localWitness_out`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.ofGraph_eq_of_iso_representative`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes.vertices_out`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions](MatchedInvolutions.md)
