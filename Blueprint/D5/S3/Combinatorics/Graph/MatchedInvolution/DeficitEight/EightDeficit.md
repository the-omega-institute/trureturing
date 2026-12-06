# Andres–Režan at Edge Deficit Eight

## Abstract

For every natural number n with 8 at most choose(n, 2), the number C(n, choose(n, 2) minus 8) of simple graph isomorphism classes admitting a strictly matched involution is 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78 at orders 5 through 15 respectively, and 79 at every order at least 16. Disconnected graphs are included, and each ordinary isomorphism class is counted once regardless of its involutions. The source definition is arXiv:2611.06703v1, Section 1. Section 2.1 uses ordinary isomorphism. Problem 8.1 asks for further values, and Table 2 gives the first seven admissible orders. Complementation and isolate removal reduce the problem to weighted connected components.

**Theorem 1.1 (Entry type injective).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.entryType_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.entryType_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Assigning each checked entry its usable connected type is injective.

**Theorem 1.2 (Entry weight eq).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.entryWeight_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.entryWeight_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The recorded weight of each entry equals the permitted multiplicity step times the edge and vertex counts of its quotient type.

**Theorem 1.3 (Original count deficit eight via components).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_via_components`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_via_components` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For every natural number n with 8 at most choose(n, 2), the number C(n, choose(n, 2) minus 8) of simple graph isomorphism classes admitting a strictly matched involution is 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78 at orders 5 through 15 respectively, and 79 at every order at least 16. Disconnected graphs are included, and each ordinary isomorphism class is counted once regardless of its involutions.

**Theorem 1.4 (Exact all-order deficit-eight count).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight` (`✓ std3`). ∎

*Resolves.* `Problems/andres-rezan-2026-problem-8-1-deficit-eight` (proved) by `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"andres-rezan-2026-problem-8-1-deficit-eight","declaration_gid":"D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For every natural number n with 8 at most choose(n, 2), the number C(n, choose(n, 2) minus 8) of simple graph isomorphism classes admitting a strictly matched involution is 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78 at orders 5 through 15 respectively, and 79 at every order at least 16. Disconnected graphs are included, and each ordinary isomorphism class is counted once regardless of its involutions.

**Definition 1.5 (Eight catalogue).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The equivalence between the fifty-two checked entry indices and the usable connected types, with verified recorded weights.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.entryType_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.entryWeight_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_via_components`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage](Catalogue/EightCatalogueCoverage.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct](Catalogue/EightCatalogueDistinct.md)
