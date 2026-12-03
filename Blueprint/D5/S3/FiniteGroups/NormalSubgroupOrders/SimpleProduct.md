# Das Problem 7.3 for Direct Products

## Abstract

Subset products of the factor orders characterize property D for finite products of nonabelian simple groups.

**Theorem 1.1 (Normality of coordinate subproducts).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.coordinateSubproduct_normal`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.coordinateSubproduct_normal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Angsuman Das (2026). *Finite groups with no two normal subgroups of the same order*. DOI: [10.48550/arXiv.2611.36043](https://doi.org/10.48550/arXiv.2611.36043). URL: <https://arxiv.org/abs/2611.36043v1>.

*Commentary.*

A coordinate subproduct consists of tuples that are the identity at every unselected coordinate. Conjugation preserves these identities.

**Theorem 1.2 (Recovery of the indices).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.coordinateSubproduct_injective`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.coordinateSubproduct_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Angsuman Das (2026). *Finite groups with no two normal subgroups of the same order*. DOI: [10.48550/arXiv.2611.36043](https://doi.org/10.48550/arXiv.2611.36043). URL: <https://arxiv.org/abs/2611.36043v1>.

*Commentary.*

Each nontrivial factor has an element other than the identity. Inserting that element at its coordinate tests whether the coordinate belongs to the selected subset.

**Theorem 1.3 (Order of a coordinate subproduct).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.card_coordinateSubproduct`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.card_coordinateSubproduct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Angsuman Das (2026). *Finite groups with no two normal subgroups of the same order*. DOI: [10.48550/arXiv.2611.36043](https://doi.org/10.48550/arXiv.2611.36043). URL: <https://arxiv.org/abs/2611.36043v1>.

*Commentary.*

Restriction to the selected indices gives a bijection to the product of the corresponding factors. Extending a tuple by the identity in all other coordinates is the inverse.

**Theorem 1.4 (Classification of normal subgroups).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.existsUnique_coordinateSubproduct`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.existsUnique_coordinateSubproduct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Angsuman Das (2026). *Finite groups with no two normal subgroups of the same order*. DOI: [10.48550/arXiv.2611.36043](https://doi.org/10.48550/arXiv.2611.36043). URL: <https://arxiv.org/abs/2611.36043v1>.

*Commentary.*

For an element of a normal subgroup with a nonidentity coordinate, the trivial center of the factor gives a noncommuting partner in that coordinate. The commutator with its coordinate inclusion belongs to the normal subgroup and is nontrivial only in that coordinate. The pullback along the coordinate inclusion is therefore a nontrivial normal subgroup of a simple factor, so it is the whole factor. Multiplying the single-coordinate elements recovers every tuple supported on the active coordinates.

**Theorem 1.5 (The subset-order criterion).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.propertyD_pi_iff_subset_order_injective`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.propertyD_pi_iff_subset_order_injective` (`✓ std3`). ∎

*Resolves.* `Problems/das-2026-property-d-simple-products` (proved) by `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.propertyD_pi_iff_subset_order_injective`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"das-2026-property-d-simple-products","declaration_gid":"D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.propertyD_pi_iff_subset_order_injective","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Angsuman Das (2026). *Finite groups with no two normal subgroups of the same order*. DOI: [10.48550/arXiv.2611.36043](https://doi.org/10.48550/arXiv.2611.36043). URL: <https://arxiv.org/abs/2611.36043v1>.

*Commentary.*

For every finite index type and every family of finite nonabelian simple groups, property D holds for the product exactly when the map sending a subset of indices to the product of the orders of its factors is injective. The empty product has order one. Factors at distinct indices remain distinct choices, so two factors of equal order give a collision between their singleton subsets.

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.card_coordinateSubproduct`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.coordinateSubproduct_injective`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.coordinateSubproduct_normal`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.existsUnique_coordinateSubproduct`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct.propertyD_pi_iff_subset_order_injective`
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct](CoprimeProduct.md)
