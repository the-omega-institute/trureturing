# The characteristic obstruction from normalized transversals

## Abstract

The dependent transversals force characteristic two by a rank-one determinant relation.

**Theorem 1.1 (A rank-one perturbation of an independent family).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.linearIndependent_rankOne_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.linearIndependent_rankOne_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a finite independent family, use a linear combination of its vectors as a common direction and add a multiple of that direction to each vector. The new family is independent exactly when one plus the sum of the products of the two sets of coefficients is nonzero. In the span of the original family, the updated coordinate matrix is the identity plus an outer product. Mathlib’s matrix determinant lemma computes its determinant.

**Theorem 1.2 (Four dependencies constrain the characteristic).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.ringChar_eq_two_of_allB_switches`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.ringChar_eq_two_of_allB_switches` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Index the six independent second endpoints by three pairs. Each replacement of a single pair by first endpoints is dependent, and the transversal of all first endpoints is dependent. The rank-one perturbation criterion converts these dependencies into equations on the three pair sums. Their combination gives two equal to zero in the field.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.linearIndependent_rankOne_iff`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.ringChar_eq_two_of_allB_switches`
