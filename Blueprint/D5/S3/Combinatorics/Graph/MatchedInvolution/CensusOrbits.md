# Exhaustive extension by edge orbits

## Abstract

An edge set of size twice m, stable under the normal involution with no fixed edge, is reached from the empty set in m extensions up to commuting relabeling.

**Theorem 1.1 (Exhaustive extension by edge orbits).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.reaches_of_steps`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.reaches_of_steps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An edge set of size twice m, stable under the normal involution with no fixed edge, is reached from the empty set in m extensions up to commuting relabeling.

**Definition 1.2 (Labels).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Labels`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Labels` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Edge labels are lists of ordered pairs of vertices.

**Definition 1.3 (Edges).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Edges`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Edges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An edge set is a finite set of unordered vertex pairs.

**Definition 1.4 (Edges of).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Convert a list of ordered vertex pairs to a set of unordered pairs.

**Definition 1.5 (Relabel).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.relabel`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.relabel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Apply a vertex map to each endpoint of each label.

**Theorem 1.6 (Edges of relabel).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf_relabel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf_relabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Converting relabeled pairs to unordered pairs is the same as mapping the unordered edge set.

**Definition 1.7 (Orbit).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.orbit`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.orbit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The orbit comprises the pair and its image under the given vertex action.

**Definition 1.8 (Extend).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.extend`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.extend` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Append an orbit, represented by its pair and the pair of images.

**Theorem 1.9 (Edges of extend).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf_extend`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf_extend` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Converting an extension yields the union of the previous edge set and the added orbit.

**Definition 1.10 (Bank).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.bank`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.bank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The list of representatives uses the least ordered endpoint pair in each two-element nondiagonal orbit.

**Theorem 1.11 (Bank covers).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.bank_covers`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.bank_covers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Each moved nondiagonal unordered pair occurs in the orbit of an entry in the bank.

**Definition 1.12 (Commutes).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Commutes`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Commutes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Two vertex maps commute when applying them in either order gives the same image at every vertex.

**Theorem 1.13 (Edge comm).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edge_comm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edge_comm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Commuting vertex maps also commute on unordered edges.

**Definition 1.14 (Reaches).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Reaches`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Reaches` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A listed label set reaches the target edge set if a commuting vertex permutation relates them.

**Definition 1.15 (Step covers).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.StepCovers`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.StepCovers` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The next list covers every legal orbit extension of every representative in the previous list.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Commutes`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Labels`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.Reaches`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.StepCovers`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.bank`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.bank_covers`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edge_comm`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf_extend`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.edgesOf_relabel`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.extend`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.orbit`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.reaches_of_steps`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.relabel`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization](CensusNormalization.md)
