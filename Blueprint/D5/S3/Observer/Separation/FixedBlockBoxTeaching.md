# Teaching a product box

## Abstract

The exact teaching budget of a product box combines the largest inside block, every outside value, and one sample per pattern with at least two outside blocks.

**Theorem 1.1 (Exact box teaching budget).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoxTeaching.teaching_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoxTeaching.teaching_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a nonempty finite set of blocks, each with a finite input set and a nonempty proper inside subset. The target gives one label when all inputs are inside and a distinct label otherwise. Competitors range over all realized fixed Boolean block compositions with the same output type.

The minimum sample size is the largest inside cardinality plus the sum of the outside cardinalities plus the number of subsets of blocks of size at least two. With n blocks, that last term is two to the power n minus one minus n. The Lean inequality places the one and n on the budget side.

A missing inside value in the positive projections allows that value to be removed from the box. A missing outside value among examples with just that block outside allows the value to be admitted. A missing pattern with at least two outside blocks allows the outer table to change at that pattern. These alternatives force the three distinct contributions.

The attaining sample covers the inside projections in parallel. It tests each outside value in an otherwise inside context and takes one point from every other nonempty pattern. The sample contains a representative cube, which fixes the competitor's outer logic up to replacing each encoder bit by its complement. The other rows identify the block memberships.

The hypotheses rule out degenerate budgets. With no blocks there is one input tuple, so a single sample is needed to distinguish two constant labels. If the two labels coincide, the target is constant. When another output label is available, every omitted point allows a competitor that changes that point alone.

## References

- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoxTeaching.teaching_budget_iff`
- Dependency: [D5/S3/Observer/Separation/FixedBlockTeaching](FixedBlockTeaching.md)
