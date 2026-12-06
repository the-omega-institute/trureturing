# Fast witness

## Abstract

Degree-preserving injective assignments decide the existence of a local edge-moving involution.

**Theorem 1.1 (Mem injective choices).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.mem_injectiveChoices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.mem_injectiveChoices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Injective choices satisfying each prescribed list of alternatives occur in the enumerated injective choices.

**Theorem 1.2 (Iso mem choices).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.iso_mem_choices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.iso_mem_choices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The images of an isomorphism lie among the injective degree-preserving choices.

**Theorem 1.3 (Local fast iff).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.localFast_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.localFast_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The finite local-witness test accepts precisely the graphs admitting an involutive automorphism moving every unordered edge.

**Theorem 1.4 (Usable fast iff).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.usableFast_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.usableFast_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The test accepts exactly the connected nonisolated graphs within the edge bound that either fit twice in the deficit or have a local edge-moving involution.

**Definition 1.5 (Local fast).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.localFast`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.localFast` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A finite search among degree-preserving injective assignments for a local edge-moving involution.

**Definition 1.6 (Usable fast).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.usableFast`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.usableFast` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Check connectivity, full support, the edge bound, and whether two copies fit or a local witness exists.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.iso_mem_choices`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.localFast`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.localFast_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.mem_injectiveChoices`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.usableFast`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.usableFast_iff`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus](ConnectedCensus.md)
