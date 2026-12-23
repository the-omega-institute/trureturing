# Weighted bijection

## Abstract

Ordinary support classes correspond bijectively to allowed connected-component multiplicities with bounded total vertex weight.

**Theorem 1.1 (Original count eq multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.originalCount_eq_multiplicities`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.originalCount_eq_multiplicities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For any admissible deficit d, the original isomorphism-class count is the cardinality of the allowed multiplicities with total d edges and vertex weight at most min(n, 2d).

**Definition 1.2 (Allowed multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.AllowedMultiplicities`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.AllowedMultiplicities` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Multiplicity functions satisfying the parity condition, the exact edge total, and the support-order bound.

**Definition 1.3 (Support multiplicity equiv).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.supportMultiplicityEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.supportMultiplicityEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An equivalence between support classes and the corresponding allowed multiplicity functions.

**Definition 1.4 (Deficit multiplicity equiv).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.deficitMultiplicityEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.deficitMultiplicityEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An equivalence between original graph classes at an admissible deficit and allowed multiplicities at support bound min(n, 2d).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.AllowedMultiplicities`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.deficitMultiplicityEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.originalCount_eq_multiplicities`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection.supportMultiplicityEquiv`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents](WeightedComponents.md)
