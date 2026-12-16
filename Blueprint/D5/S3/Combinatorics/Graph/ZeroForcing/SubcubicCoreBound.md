# Numerical bounds for the complement component

## Abstract

Arithmetic incidence bounds restrict the core size in a strict rank-three failure.

**Theorem 1.1 (Core order at most nine).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound.core_order_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound.core_order_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n be the ambient order from 11 through 34, m the core order, q the number of eligible pairs, s the number of productive pairs, and t the number of productive triples, between one and n. Let x and y count successful triples and quadruples. The numerical hypotheses are 3t ≤ 2s, s ≤ q, (n−4)s + 3t ≤ 3x, (n−12)s + 13t ≤ x + (12−n)s with natural subtraction, (n−9)q + 4t ≤ x, y ≤ (n−4)t, and m + t ≤ q + 2 + floor(t/4). Under x² < (n choose 2) × y, the core has at most nine vertices, and at most eight when n is at least 12. The proof eliminates s using its lower bound and bounds q by the deletion inequality under the negated conclusion. The resulting lower bound on x is lowerCount n t. The closed premise checkLowerCount verifies (n choose 2) × (n−4) × t ≤ (lowerCount n t)² for every 11 ≤ n ≤ 34 and 1 ≤ t ≤ n. SubcubicSizeReduction.violating_component_order_le supplies the graph inequalities in those ranges and applies core_order_le to bound the violating component.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound.core_order_le`
