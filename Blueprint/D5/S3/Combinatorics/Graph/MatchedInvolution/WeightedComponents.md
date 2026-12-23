# Weighted components

## Abstract

Connected-component multiplicities preserve edge and vertex weights and encode the parity condition for edge-moving involutions.

**Theorem 1.1 (Component multiplicity eq).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.componentMultiplicity_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.componentMultiplicity_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Counting occurrences of the component's quotient type recovers its ordinary component multiplicity.

**Theorem 1.2 (Multiplicities iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Isomorphic supported graphs have identical multiplicity functions on connected types.

**Theorem 1.3 (Allowed iff has edge free).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.allowed_iff_hasEdgeFree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.allowed_iff_hasEdgeFree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For a supported graph with the given edge bound, each type without a local edge-moving involution must occur an even number of times, and this condition suffices for an edge-moving involution.

**Theorem 1.4 (Assemble support).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The dependent disjoint union of the prescribed connected types has no isolated vertices.

**Theorem 1.5 (Assemble vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_vertices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_vertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The number of vertices of the assembled graph is the weighted sum of component orders.

**Theorem 1.6 (Assemble edges).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The number of edges of the assembled graph is the weighted sum of component edge counts.

**Theorem 1.7 (Multiplicities assemble).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities_assemble`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities_assemble` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Under the edge bound, decomposition of the assembled graph recovers the prescribed multiplicities.

**Definition 1.8 (Multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For each connected isomorphism type, count the components of that type.

**Definition 1.9 (Allowed).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.Allowed`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.Allowed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Each type without a local witness has even multiplicity.

**Definition 1.10 (Vertex weight).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.vertexWeight`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.vertexWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The sum of each type's vertex order times its multiplicity.

**Definition 1.11 (Edge weight).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.edgeWeight`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.edgeWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The sum of each type's edge count times its multiplicity.

**Definition 1.12 (Assemble).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The dependent disjoint union with the prescribed number of copies of each connected representative.

**Definition 1.13 (Assemble multiplicities iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assembleMultiplicitiesIso`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assembleMultiplicitiesIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The original supported graph is isomorphic to the disjoint union specified by its multiplicities.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.Allowed`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.allowed_iff_hasEdgeFree`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assembleMultiplicitiesIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_support`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.assemble_vertices`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.componentMultiplicity_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.edgeWeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities_assemble`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.multiplicities_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents.vertexWeight`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly](ComponentAssembly.md)
