# Chunk coverage

## Abstract

Coverage of lists extends to concatenation and to larger representative lists containing a checked selection.

**Theorem 1.1 (Covers append).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage.covers_append`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage.covers_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Two covered lists have a covered concatenation.

**Theorem 1.2 (Covers select next).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage.covers_selectNext`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage.covers_selectNext` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Coverage by a checked selection of representatives implies coverage by the full next list.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage.covers_append`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage.covers_selectNext`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus](ConnectedCensus.md)
