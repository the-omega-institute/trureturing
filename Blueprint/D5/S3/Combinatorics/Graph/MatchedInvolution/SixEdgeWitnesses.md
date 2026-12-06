# Distinct support witnesses

## Abstract

The twenty-two verified supports have distinct computed graph signatures. The signature is invariant under graph isomorphism, so the supports are pairwise nonisomorphic.

**Theorem 1.1 (Distinct support witnesses).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.sixEdgeWitness_nonisomorphic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.sixEdgeWitness_nonisomorphic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The twenty-two verified supports have distinct computed graph signatures. The signature is invariant under graph isomorphism, so the supports are pairwise nonisomorphic.

**Theorem 1.2 (Counting from an exhaustive support list).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.originalCount_deficitSix_of_complete_witnesses`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.originalCount_deficitSix_of_complete_witnesses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Assume every graph of order at most twelve with no isolated vertices, exactly six edges and an involutive automorphism moving every unordered edge is isomorphic to a listed witness. The witnesses of order at most the smaller of n and twelve then correspond bijectively to the ordinary isomorphism classes of such graphs within that bound. The count at order twelve and sixty edges is twenty-two, and for every n at least four the deficit-six count equals sixCumulative n.

**Definition 1.3 (Six edge witness).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.sixEdgeWitness`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.sixEdgeWitness` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An index from zero to twenty-one chooses a nonisolated six-edge complement with an edge-moving involution.

**Definition 1.4 (Six edge census complete).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.SixEdgeCensusComplete`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.SixEdgeCensusComplete` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Every six-edge support of order at most twelve admitting an edge-moving involution is isomorphic to a listed witness.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.SixEdgeCensusComplete`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.originalCount_deficitSix_of_complete_witnesses`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.sixEdgeWitness`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.sixEdgeWitness_nonisomorphic`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix](DeficitSix.md)
