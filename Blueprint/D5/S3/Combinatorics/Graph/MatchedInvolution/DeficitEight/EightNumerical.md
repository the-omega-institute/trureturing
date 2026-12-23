# Eight numerical

## Abstract

The bounded copy-index recurrence agrees with the general two-weight convolution. The numerical weight and histogram tables supply checked inputs for the all-order count reduction.

**Theorem 1.1 (Coefficient fast eq).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For any list of weights with positive edge costs, limiting the copy index in the coefficient recurrence to the feasible edge range preserves its value.

**Definition 1.2 (Weights).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.weights`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.weights` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The list of least positive multiplicity weights for the fifty-two usable connected types at deficit eight.

**Definition 1.3 (Deficit eight count).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.deficitEightCount`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.deficitEightCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The cumulative table through order sixteen, evaluated at the minimum of the requested order and sixteen.

**Definition 1.4 (Support histogram).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.supportHistogram`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.supportHistogram` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The exact support-order table, with zero outside the list.

**Definition 1.5 (Coefficient fast).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The coefficient recurrence with the copy index limited by division of the edge budget by the first edge cost.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.deficitEightCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.supportHistogram`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.weights`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution](../WeightedConvolution.md)
