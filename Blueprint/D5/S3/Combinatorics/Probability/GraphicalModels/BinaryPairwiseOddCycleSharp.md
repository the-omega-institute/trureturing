# Sharp upper gaps on binary pairwise odd cycle graphs

## Abstract

BinaryPairwiseOddCycleSharp

**Theorem 1.1 (Actual cycle support and real table mass bound).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.upper_from_no_adjacent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.upper_from_no_adjacent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the cyclic group of odd order 2q+1, a support with no adjacent ones has at most q vertices, since it is disjoint from its successor shift. In a nonnegative real table with adjacent 11 mass zero every positive-mass assignment obeys this support bound. Summing over all singleton readouts yields the exact real upper inequality on the all-zero cell.

**Theorem 1.2 (Literal odd-cycle rotated and three-color witness margins).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.oddCycle_all_pair_margins_scaled`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.oddCycle_all_pair_margins_scaled` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cyclic group ZMod of order 2q+1 carries an actual simple cycle graph. The three-color row table and the integer rotation-row table with q-1 empty rows have exactly q-scaled pair marginal cells on every actual graph edge. The protected categorical marginal is consumed directly; singleton and total identities are proved by explicit finite row-map pushforwards rather than numerical enumeration.

**Theorem 1.3 (Odd-cycle exact maxima at every residue scale).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.oddCycle_all_residue_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.oddCycle_all_residue_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive b at most q, at canonical margin scale b on the odd cycle of length 2q+1 the real maximum all-zero mass is b times (q-1) divided by q, and the exact integer maximum is b-1. Both extrema are attained. A surjective longer-to-shorter odd-cycle graph walk fold transports the shorter integer rotation witness, preserving every literal vertex and edge-pair readout. The integer bound follows from the exact real upper inequality and integrality; no semigroup normality premise is needed for this explicit family.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.oddCycle_all_pair_margins_scaled`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.oddCycle_all_residue_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.upper_from_no_adjacent`
- Dependency: [D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap](BinaryPairwiseCycleGap.md)
