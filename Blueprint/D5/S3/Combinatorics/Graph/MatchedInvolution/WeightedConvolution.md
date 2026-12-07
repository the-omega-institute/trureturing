# Weighted convolution

## Abstract

A two-weight recurrence counts finite multiplicity configurations by their total edges and vertices.

**Theorem 1.1 (Multiplicity le edges).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.multiplicity_le_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.multiplicity_le_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

If all edge weights are positive, every coordinate of a configuration with edge weight e is bounded by e.

**Theorem 1.2 (Finite configurations).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.finite_configurations`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.finite_configurations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Positive edge weights ensure the configurations at any prescribed edge and vertex weight form a finite type.

**Theorem 1.3 (Coefficient eq card).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.coefficient_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.coefficient_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The recursively defined coefficient counts all multiplicity configurations of the given exact edge and vertex weights, when the edge weights are positive.

**Theorem 1.4 (Cumulative eq card).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.cumulative_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.cumulative_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The cumulative coefficient counts configurations with the given edge weight and vertex weight at most the specified bound.

**Definition 1.5 (Configurations).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.Configurations`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.Configurations` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Multiplicity coordinates with the prescribed edge and vertex sums.

**Definition 1.6 (Coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.coefficient`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.coefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The recursive count formed by summing over multiplicities of the first weight and recursing on the remaining weights.

**Definition 1.7 (Cumulative).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.cumulative`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.cumulative` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The sum of coefficients through the specified vertex order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.Configurations`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.coefficient`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.coefficient_eq_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.cumulative`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.cumulative_eq_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.finite_configurations`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution.multiplicity_le_edges`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection](WeightedBijection.md)
