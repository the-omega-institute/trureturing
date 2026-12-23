# Cut certificates

## Abstract

A separating cut or a failed local-witness test proves that a representative is unusable at deficit eight.

**Theorem 1.1 (Unusable of cut).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates.unusable_of_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates.unusable_of_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

If two vertices lie on opposite sides of a cut and every edge stays on one side, the graph is disconnected and fails the usability test.

**Theorem 1.2 (Unusable of nonlocal).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates.unusable_of_nonlocal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates.unusable_of_nonlocal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

When two copies exceed deficit eight and the local-witness test fails, the graph fails the usability test.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates.unusable_of_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates.unusable_of_nonlocal`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/WitnessTables](WitnessTables.md)
