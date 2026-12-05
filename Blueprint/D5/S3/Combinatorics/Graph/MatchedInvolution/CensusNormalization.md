# Normal form for an involution

## Abstract

Every involution on n vertices is conjugate to one exchanging the first k adjacent pairs and fixing the remaining vertices, with twice k at most n.

**Theorem 1.1 (Normal form for an involution).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.exists_normal_conjugacy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.exists_normal_conjugacy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Every involution on n vertices is conjugate to one exchanging the first k adjacent pairs and fixing the remaining vertices, with twice k at most n.

**Definition 1.2 (Act).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

When twice k is at most n, the action exchanges adjacent pairs among the first twice k vertices and fixes the rest. The raw action returns the original vertex if its computed image is out of range.

**Theorem 1.3 (Act involutive).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The normal action is involutive when twice k is at most n.

**Definition 1.4 (Normal perm).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.normalPerm`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.normalPerm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

When twice k is at most n, exchanging adjacent pairs among the first twice k vertices and fixing the rest gives a permutation that is its own inverse.

**Theorem 1.5 (Act ne iff).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act_ne_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act_ne_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

When twice k is at most n, the normal action moves precisely the vertices below twice k.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act_involutive`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.act_ne_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.exists_normal_conjugacy`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.normalPerm`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses](SixEdgeWitnesses.md)
