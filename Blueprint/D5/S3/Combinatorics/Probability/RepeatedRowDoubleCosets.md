# Exact cyclic double-coset geometry of repeated-row observation holes

## Abstract

RepeatedRowDoubleCosets

**Theorem 1.1 (A full two-translation orbit is exactly a cyclic subgroup double coset).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.shiftOrbit_iff_doubleCoset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.shiftOrbit_iff_doubleCoset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both integer exponents, including inverse powers, belong to the equivalence-generated orbit. Conversely the subgroup double-coset relation is an equivalence containing both elementary translations.

**Definition 1.2 (Each literal double-coset product fiber is equivalent to the conjugated cyclic subgroup intersection).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbitFiberEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbitFiberEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Using one fixed factorization, every other pair is determined by one intersection element t and its conjugate inverse in the right subgroup. The explicit inverse recovers t from the first components.

**Theorem 1.3 (Orbit cardinal times intersection cardinal is exactly the product of the two group element orders).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbit_card_mul_intersection`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbit_card_mul_intersection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the two actual cyclic subgroups maps onto the orbit. Every fiber has the same cardinal from the explicit equivalence, and a sigma-fiber equivalence gives integral cardinal identity.

**Theorem 1.4 (Actual repeated-row hole criterion is entire cyclic double-coset support and zero twisted moment).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.repeated_hole_iff_cyclic_doubleCoset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.repeated_hole_iff_cyclic_doubleCoset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The preceding orbit theorem translates the complete real support condition into double-coset geometry without changing the signed integer or positive integer model.

**Theorem 1.5 (The orbit has minimum possible cardinal exactly when the return product normalizes the cyclic subgroup).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbit_card_eq_order_iff_normalizer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbit_card_eq_order_iff_normalizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact fiber count forces the intersection to have the full cyclic subgroup cardinal. Finite injectivity and surjectivity recover the actual Mathlib subgroup normalizer condition.

**Theorem 1.6 (All minimum-degree repeated-row baseline holes are exactly full orbit indicators at normalizing returns with eligible twisted moment).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.repeated_minimum_hole_iff_normalizer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.repeated_minimum_hole_iff_normalizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At degree equal to the transfer order, support of a full orbit forces equality of its cardinal and total capacity, so all occupied labels have precisely one unit and all others zero. This is the complete minimum-degree classification within the stated baseline target model.

**Theorem 1.7 (Each cyclic double-coset indicator realizes exact degree controlled by the intersection, with signed eligibility the only remaining obstruction).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.doubleCoset_indicator_hole_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.doubleCoset_indicator_hole_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer indicator has total mass equal to the orbit cardinal. The product with the intersection cardinal equals the square of the transfer order, and the true relative-lattice hole iff is the actual twisted moment condition.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.doubleCoset_indicator_hole_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbitFiberEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbit_card_eq_order_iff_normalizer`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.orbit_card_mul_intersection`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.repeated_hole_iff_cyclic_doubleCoset`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.repeated_minimum_hole_iff_normalizer`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets.shiftOrbit_iff_doubleCoset`
- Dependency: [D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles](RepeatedRowOrderHoles.md)
