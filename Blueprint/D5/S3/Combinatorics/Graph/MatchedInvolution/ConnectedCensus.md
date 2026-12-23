# Connected census

## Abstract

Checked insertion and relabeling cover every simple graph at a specified edge count.

**Theorem 1.1 (Check level sound).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.checkLevel_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.checkLevel_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

If the finite insertion checker accepts its rows, every permitted new unordered edge of every preceding representative reaches a listed next representative by a permutation.

**Theorem 1.2 (Relabel covered).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.relabel_covered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.relabel_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Starting from the empty edge list, the level coverage relation gives a relabeling to a representative at every checked edge count.

**Theorem 1.3 (Graph covered).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.graph_covered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.graph_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A simple graph on the fixed finite carrier with the specified edge count is isomorphic to a graph represented by the corresponding level.

**Theorem 1.4 (Edge count eq).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.edgeCount_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.edgeCount_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The computed count of distinct unordered edges is the cardinality of the graph's edge set.

**Definition 1.5 (Level covers).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.LevelCovers`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.LevelCovers` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For each preceding representative and each absent edge, some next representative is its relabeling after insertion.

**Definition 1.6 (Check level).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.checkLevel`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.checkLevel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Check the finite table supplying a relabeling for each required insertion.

**Definition 1.7 (Graph relabel).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.graphRelabel`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.graphRelabel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An isomorphism from a graph to the graph represented by a relabelled edge list.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.LevelCovers`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.checkLevel`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.checkLevel_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.edgeCount_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.graphRelabel`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.graph_covered`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.relabel_covered`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedCatalogue](WeightedCatalogue.md)
