# Andres–Režan at Edge Deficit Six

## Abstract

For nonnegative n and m with m + 6 = choose(n, 2), n is at least four. The number C(n, m) of ordinary isomorphism classes is 0, 2, 6, 11, 16, 19, 20 and 21 at orders four through eleven and 22 at every order at least twelve. The graphs can be disconnected. Other parameter pairs are outside this family.

**Theorem 1.1 (Domain of the deficit-six family).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.deficitSix_domain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.deficitSix_domain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For nonnegative integers n and m, m + 6 = choose(n, 2) holds exactly when n is at least four and m equals choose(n, 2) minus six.

**Theorem 1.2 (Exhaustiveness of the twenty-two supports).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeCensusComplete`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeCensusComplete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Every nonisolated six-edge graph admitting an involution with two-element edge orbits is isomorphic to a listed witness.

**Theorem 1.3 (Exact support orders).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeWitness_order_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeWitness_order_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The support counts by order four through twelve are 0, 2, 4, 5, 5, 3, 1, 1 and 1.

**Theorem 1.4 (The deficit-six count).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For nonnegative n and m with m + 6 = choose(n, 2), n is at least four. The number C(n, m) of ordinary isomorphism classes is 0, 2, 6, 11, 16, 19, 20 and 21 at orders four through eleven and 22 at every order at least twelve. The graphs can be disconnected. Other parameter pairs are outside this family.

**Theorem 1.5 (Original count deficit six).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The count at twelve vertices and sixty edges is 22, and the cumulative formula holds at each admissible order.

**Theorem 1.6 (Original count deficit six plateau).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_plateau`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_plateau` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The count equals 22 at every order at least twelve.

**Theorem 1.7 (Original count deficit six lt 22).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_lt_22`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_lt_22` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

At every admissible order below twelve the count is strictly less than 22.

**Theorem 1.8 (Original count deficit six small).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_small`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_small` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The values at orders four through eleven are 0, 2, 6, 11, 16, 19, 20 and 21 in order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.deficitSix_domain`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_lt_22`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_plateau`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix_small`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeCensusComplete`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeWitness_order_counts`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder04](CensusOrder04.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder05](CensusOrder05.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder06](CensusOrder06.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder07](CensusOrder07.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder08](CensusOrder08.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder09](CensusOrder09.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder10](CensusOrder10.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder11](CensusOrder11.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder12](CensusOrder12.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction](CensusReduction.md)
