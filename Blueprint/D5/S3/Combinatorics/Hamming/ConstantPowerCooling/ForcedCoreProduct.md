# Forced pairs in a cooling shadow

## Abstract

The intersection of members through a point controls the replication of a forced pair.

**Definition 1.1 (Common points of a finite family).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.commonCore`

*Formalization.* `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.commonCore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The common core consists of the vertices in every member of the family.

**Theorem 1.2 (Intersection and union of maximum cliques).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.maximum_clique_core_union`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.maximum_clique_core_union` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This finite form of Hajnal's clique lemma follows the argument in Research 23. For any nonempty family of maximum cliques of size r, the intersection and union sizes sum to at least twice r. When adding a clique, its overlap with the old union together with the old core is still a clique. Thus any loss from the core is at most the gain in the union.

**Theorem 1.3 (Product bound for a forced pair).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.forced_core_product_112`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.forced_core_product_112` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On 112 points, assume every nine-set meets every ordinary eleven-block in at most one point and the shadow has no ten-clique. If every member through an active x contains a distinct y, their union misses both ordinary neighborhoods. For replications 10 - a and 10 - b its size is at most 12 + ab. The clique lemma therefore gives a core of size c satisfying c + ab at least six.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.commonCore`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.forced_core_product_112`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.maximum_clique_core_union`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses](PackingCommonMisses.md)
