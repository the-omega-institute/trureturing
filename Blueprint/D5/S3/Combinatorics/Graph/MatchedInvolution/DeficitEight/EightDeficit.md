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

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For every natural number n with 8 at most choose(n, 2), the number C(n, choose(n, 2) minus 8) of simple graph isomorphism classes admitting a strictly matched involution is 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78 at orders 5 through 15 respectively, and 79 at every order at least 16. Disconnected graphs are included, and each ordinary isomorphism class is counted once regardless of its involutions.

**Theorem 1.5 (Original count deficit eight plateau).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_plateau`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_plateau` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

At every natural vertex order at least sixteen, the deficit-eight count is 79.

**Theorem 1.6 (Original count deficit eight eq 79 iff).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_eq_79_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_eq_79_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For every natural order n with 8 at most choose(n, 2), C(n, choose(n, 2) minus 8) equals 79 exactly when n is at least sixteen.

**Theorem 1.7 (Deficit eight support histogram).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.deficitEight_support_histogram`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.deficitEight_support_histogram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Among support classes with eight edges and order at most sixteen, the exact-order counts are zero through order four and 1, 4, 9, 14, 17, 13, 9, 6, 3, 1, 1, 1 at orders five through sixteen.

**Definition 1.8 (Eight catalogue).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The equivalence between the fifty-two checked entry indices and the usable connected types, with verified recorded weights.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.deficitEight_support_histogram`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.eightCatalogue`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.entryType_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.entryWeight_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_eq_79_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_plateau`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.originalCount_deficitEight_via_components`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage](Catalogue/EightCatalogueCoverage.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct](Catalogue/EightCatalogueDistinct.md)
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/DeficitEightSupport](DeficitEightSupport.md)
