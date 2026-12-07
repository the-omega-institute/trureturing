# Property D and Coprime Products

## Abstract

Subgroup projections recover their orders in a coprime product.

**Theorem 1.1 (Orders of the projections).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct.coprime_projection_orders`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct.coprime_projection_orders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Angsuman Das (2026). *Finite groups with no two normal subgroups of the same order*. DOI: [10.48550/arXiv.2611.36043](https://doi.org/10.48550/arXiv.2611.36043). URL: <https://arxiv.org/abs/2611.36043v1>.

*Commentary.*

The subgroup equivalence for coprime products expresses each subgroup as the product of its projections. A gcd with either ambient factor order recovers the corresponding projection order.

**Theorem 1.2 (Property D for the product).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct.propertyD_prod_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct.propertyD_prod_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Angsuman Das (2026). *Finite groups with no two normal subgroups of the same order*. DOI: [10.48550/arXiv.2611.36043](https://doi.org/10.48550/arXiv.2611.36043). URL: <https://arxiv.org/abs/2611.36043v1>.

*Commentary.*

Projection sends normal subgroups to normal subgroups. Equality of total order yields equality of the projection orders. Conversely, taking the product with the entire other factor tests property D for each factor.

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct.coprime_projection_orders`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct.propertyD_prod_iff`
- Dependency: [D5/S3/FiniteGroups/SubgroupConjugacyRatio](../SubgroupConjugacyRatio.md)
