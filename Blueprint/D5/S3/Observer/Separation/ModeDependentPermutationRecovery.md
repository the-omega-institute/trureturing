# Recovery from Mode-Dependent Permuted Rows

## Abstract

Two permuted coefficient rows determine a permutation composite under an exact condition on ties and modes.

**Definition 1.1 (Mode-independent comparisons).**

Lean statement: `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.SameWeakOrder`

*Formalization.* `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.SameWeakOrder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For one family of rows, every pair of positions has the same weak comparison in every mode. For partially ordered coefficients, ties therefore persist across modes.

**Definition 1.2 (The two permuted rows).**

Lean statement: `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.readout`

*Formalization.* `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.readout` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix a position x and choose A and B separately from the permutations of the same position type. The mode is m = A(x). The readout consists of the row a(m) reindexed by the inverse of A and the row b(m) reindexed by the inverse of B. The two row families may have different value types.

**Theorem 1.3 (Exact criterion for recovery).**

Lean statement: `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.recovery_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.recovery_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the position type be finite and give the two coefficient types linear orders. Suppose each row family has mode-independent comparisons. A single decoder returns B(A(x)) for every pair of permutations exactly when all second rows are injective and at least one of two conditions holds. The first alternative is that in any mode the first-row coefficient at x differs from all other coefficients in that row. The second is that the pair of rows distinguishes all modes.

Equal readouts give equal coefficient multisets in each family. Within a family, order the positions to sort the row in one mode. The same ordering sorts the row in the other mode, so the original rows agree pointwise. Injectivity of the second row recovers B. A singleton first-row fiber at x forces equality of the modes, as does injectivity of the paired rows.

For necessity, a tie in a second row persists at the mode given by one of the tied positions. Swapping those two inputs of the second permutation keeps the readout and changes the target. When two modes share both rows and x has a first-row tie, choose the first permutation to send the two tied positions to the two modes. Swapping its inputs changes the mode and keeps the readout, with the second permutation fixed at the identity.

The linear order allows all coefficients to be sorted. Incomparable coefficients can exchange positions while preserving comparison data. Finiteness gives uniqueness of the monotone rearrangement. On an infinite chain, a shift of values can be absorbed by shifting positions. With different orderings across modes, a change of order can cancel a reindexing, and a tie in one second row need not persist at the mode used to witness ambiguity.

For real coefficient rows, take a jointly affinely independent family of vectors indexed by the two disjoint copies of the position type. If the combined total weight is the same in every mode, the weighted vector sum has the same fibers as the pair of permuted rows. Equality of two vector sums gives a vanishing linear combination whose coefficient difference sums to zero, so affine independence forces every coefficient to agree. A change of combined mass need not give a zero-sum difference. Without joint affine independence a nonzero zero-sum weight difference can have zero vector sum. The same recovery criterion therefore applies to this vector readout.

## References

- Truth anchor: `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.SameWeakOrder`
- Truth anchor: `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.readout`
- Truth anchor: `D5/S3/Observer/Separation/ModeDependentPermutationRecovery.recovery_iff`
- Dependency: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion](../../ConceptDynamics/Restoration/TargetRecoveryCriterion.md)
