# Ordered deletions translated by XOR

## Abstract

Two distinct deleted indices yield equal XOR readings at at most one position.

**Definition 1.1 (Indexed XOR reading).**

Lean statement: `D5/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor.read`

*Formalization.* `D5/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor.read` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The offset, deleted index and position are natural numbers. Take the position itself if it lies strictly before the deleted index, or the position plus one otherwise. Apply XOR with the deleted index and then with the offset.

**Theorem 1.2 (Agreement at at most one position).**

Lean statement: `D5/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor.agreement_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor.agreement_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a common offset. If two distinct deleted indices give equal readings at each of two positions, then the positions are equal.

An agreement must occur between the smaller and larger deleted index, including the smaller endpoint only. The XOR of the agreeing position and its successor equals the XOR of the two indices. Divide the indices and positions by the power of two at the highest differing digit. The two deleted indices and every agreeing adjacent pair must cross the same consecutive quotient boundary.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor.agreement_unique`
- Truth anchor: `D5/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor.read`
