# Admissible vertex orders

## Abstract

A finite simple graph can have six missing edges precisely at orders at least four.

**Theorem 1.1 (Admissible vertex orders).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.six_le_choose_two_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.six_le_choose_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A finite simple graph can have six missing edges precisely at orders at least four.

**Theorem 1.2 (Stabilization of the support count).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_stabilizes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_stabilizes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

At every order at least twelve the support bound is twelve. The count equals the count at twelve vertices and sixty edges.

**Definition 1.3 (Support classes finite).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportClassesFinite`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportClassesFinite` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

There are finitely many support classes for each given order bound and edge cardinality.

**Theorem 1.4 (Support graphs six order ge four).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportGraphs_six_order_ge_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportGraphs_six_order_ge_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A six-edge support has at least four vertices.

**Theorem 1.5 (Original count deficit six eq support count).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_supportCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_supportCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

At each admissible order the deficit-six count equals the number of six-edge supports of order at most the smaller of n and twelve.

**Theorem 1.6 (Original count deficit six eq 22 of census).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_22_of_census`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_22_of_census` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

If the support census has 22 classes then every original count from order twelve onward is 22.

**Definition 1.7 (Six cumulative).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.sixCumulative`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.sixCumulative` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The cumulative counts form the list 0, 2, 6, 11, 16, 19, 20, 21, 22, indexed by the order capped at twelve and reduced by four.

**Theorem 1.8 (Original count deficit six of bounded census).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_of_bounded_census`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_of_bounded_census` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The support counts through order twelve determine the count at every admissible order.

**Definition 1.9 (Support classes embedding).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportClassesEmbedding`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportClassesEmbedding` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Increasing the order bound injects the support classes into the larger quotient.

**Theorem 1.10 (Card support classes lt of witness).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.card_supportClasses_lt_of_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.card_supportClasses_lt_of_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A support above the smaller bound exhibits an extra class in the larger quotient.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.card_supportClasses_lt_of_witness`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_22_of_census`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_supportCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_of_bounded_census`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_stabilizes`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.sixCumulative`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.six_le_choose_two_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportClassesEmbedding`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportClassesFinite`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportGraphs_six_order_ge_four`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions](MatchedInvolutions.md)
