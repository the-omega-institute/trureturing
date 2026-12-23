# Component assembly

## Abstract

Disjoint unions of connected graphs have component indices and edge sets represented by dependent sums.

**Theorem 1.1 (Family reachable index).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.family_reachable_index`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.family_reachable_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Any walk between vertices of the dependent disjoint union stays in a single summand.

**Definition 1.2 (Family component equiv).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyComponentEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyComponentEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The components of a disjoint union of connected graphs are indexed by the summands.

**Definition 1.3 (Family component iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyComponentIso`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyComponentIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A connected component of the union is isomorphic to its summand.

**Definition 1.4 (Family iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyIso`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A bijection of summand indices together with isomorphisms of summands induces a graph isomorphism of disjoint unions.

**Definition 1.5 (Family edge equiv).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyEdgeEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyEdgeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The edge set of the disjoint union is equivalent to the dependent sum of the summand edge sets.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyComponentEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyComponentIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyEdgeEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.familyIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly.family_reachable_index`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes](ConnectedTypes.md)
