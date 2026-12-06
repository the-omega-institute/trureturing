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

At every order n at least twelve the support bound is twelve. The count with choose(n, 2) minus six edges equals the count at twelve vertices and sixty edges.

**Theorem 1.3 (Support graphs six order ge four).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportGraphs_six_order_ge_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportGraphs_six_order_ge_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A six-edge support has at least four vertices.

**Theorem 1.4 (Original count deficit six eq support count).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_supportCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_supportCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For n at least four, the deficit-six count equals the number of ordinary isomorphism classes of graphs of order at most the smaller of n and twelve with no isolated vertices, exactly six edges and an involutive automorphism moving every unordered edge.

**Definition 1.5 (Six cumulative).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.sixCumulative`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.sixCumulative` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The cumulative counts form the list 0, 2, 6, 11, 16, 19, 20, 21, 22, indexed by the order capped at twelve and reduced by four.

**Theorem 1.6 (Original count deficit six of bounded census).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_of_bounded_census`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_of_bounded_census` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For each b from four through twelve, assume that sixCumulative b counts the ordinary isomorphism classes of graphs of order at most b with no isolated vertices, exactly six edges and an involutive automorphism moving every unordered edge. This determines the deficit-six count at every order n at least four by taking b to be the smaller of n and twelve.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_eq_supportCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_of_bounded_census`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.originalCount_deficitSix_stabilizes`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.sixCumulative`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.six_le_choose_two_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix.supportGraphs_six_order_ge_four`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions](MatchedInvolutions.md)
