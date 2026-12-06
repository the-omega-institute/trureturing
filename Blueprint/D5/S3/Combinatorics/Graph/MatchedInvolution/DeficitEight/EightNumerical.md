# Eight numerical

## Abstract

The two-weight convolution computes exact support counts and their cumulative values through order sixteen.

**Theorem 1.1 (Coefficient fast eq).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For any list of weights with positive edge costs, limiting the copy index in the coefficient recurrence to the feasible edge range preserves its value.

**Theorem 1.2 (Eight coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For each support order from zero through sixteen, the coefficient of edge weight eight equals the explicit histogram. The nonzero entries at orders five through sixteen are 1, 4, 9, 14, 17, 13, 9, 6, 3, 1, 1, 1.

**Theorem 1.3 (Eight cumulative).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_cumulative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_cumulative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

At every order from zero through sixteen, summing the checked coefficients gives the cumulative count. The values through order four are zero, followed by 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78, 79.

**Definition 1.4 (Weights).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.weights`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.weights` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The list of least positive multiplicity weights for the fifty-two usable connected types at deficit eight.

**Definition 1.5 (Deficit eight count).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.deficitEightCount`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.deficitEightCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The cumulative table through order sixteen, evaluated at the minimum of the requested order and sixteen.

**Definition 1.6 (Support histogram).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.supportHistogram`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.supportHistogram` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The exact support-order table, with zero outside the list.

**Definition 1.7 (Coefficient fast).**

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
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_coefficient`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_cumulative`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.supportHistogram`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.weights`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution](../WeightedConvolution.md)
