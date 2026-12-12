# Connected induced subgraphs of prescribed order

## Abstract

Finite connected graphs admit connected induced sets and prefixes.

**Theorem 1.1 (Connected vertex set of a given size).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced.exists_finset_card_induce_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced.exists_finset_card_induce_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive k up to the order of a finite connected graph, there is a set of exactly k vertices inducing a connected subgraph. Starting from a single vertex, each proper connected set can be enlarged across an edge leaving it.

**Theorem 1.2 (Connected prefix omitting one vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced.exists_connected_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced.exists_connected_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a connected graph on n plus one vertices with n positive, there is an injective labeling of n vertices whose induced graph is connected. The one vertex outside the labeling is adjacent to a labeled vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced.exists_connected_prefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced.exists_finset_card_induce_connected`
