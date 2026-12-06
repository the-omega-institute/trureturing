# Counting collisions in modular assignments

## Abstract

Counting collisions in modular assignments.

**Definition 1.1 (pairs).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairs`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The comparison pairs are distinct indices in strictly increasing order.

**Definition 1.2 (pairWeight).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairWeight`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pair weight counts distinct ordered coefficient positions that collide at the two compared inputs.

**Theorem 1.3 (arrange_large5).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_large5`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_large5` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a modulus at least 49 coprime to 210, cross-products lift to natural-number equalities. The five-coefficient block has no repeated ratio for distinct ordered positions, so collision counting supplies a valid permutation.

**Definition 1.4 (consecutive6).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.consecutive6`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.consecutive6` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The large-order six-element exponent block is 2 through 7.

**Definition 1.5 (productTable).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.productTable`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.productTable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each entry multiplies a coefficient by a generator coordinate in the full residue ring.

**Definition 1.6 (ratioMultiplicity).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.ratioMultiplicity`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.ratioMultiplicity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The multiplicity counts distinct ordered exponent positions with the prescribed cross-product equality.

**Definition 1.7 (sameRatio).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.sameRatio`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.sameRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Boolean tests a prescribed ratio in either orientation by cross multiplication.

**Theorem 1.8 (pairWeight_le_ratioMultiplicity).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairWeight_le_ratioMultiplicity`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairWeight_le_ratioMultiplicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the cross-products are below the modulus, one colliding assignment bounds the complete pair weight by its rational ratio multiplicity.

**Theorem 1.9 (arrange_of_modular_weight).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_of_modular_weight`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_of_modular_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n + 2 positions, a total pair weight strictly below (n + 2)(n + 1) yields an injective scaled permutation.

**Definition 1.10 (multiplierEdges).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.multiplierEdges`

*Formalization.* `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.multiplierEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An unordered edge records a multiplier relation in either orientation between the two indexed coordinates.

**Theorem 1.11 (card_multiplierEdges_le).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.card_multiplierEdges_le`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.card_multiplierEdges_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Injective coordinates give at most one outgoing directed edge per index. Sorting endpoints covers the unordered multiplier edges.

**Theorem 1.12 (sum_multiplierEdges_indicator).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.sum_multiplierEdges_indicator`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.sum_multiplierEdges_indicator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the indicator over increasing index pairs counts each unordered multiplier edge once.

**Theorem 1.13 (mem_multiplierEdges_of_collision).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.mem_multiplierEdges_of_collision`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.mem_multiplierEdges_of_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A modular collision identifies the ratio multiplier of the two coefficient positions and hence supplies a directed edge.

**Theorem 1.14 (arrange_large6).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_large6`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_large6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct unit coordinates at a modulus at least 49 coprime to 210, the six-coordinate collision mass is at most 27. The strict bound below 30 yields the exponent assignment.

## References

- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_large5`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_large6`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_of_modular_weight`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.card_multiplierEdges_le`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.consecutive6`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.mem_multiplierEdges_of_collision`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.multiplierEdges`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairWeight`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairWeight_le_ratioMultiplicity`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairs`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.productTable`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.ratioMultiplicity`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.sameRatio`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.sum_multiplierEdges_indicator`
- Dependency: [D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks](VandermondeBlocks.md)
