# Cyclic and bitwise heaps on a compatible tower

## Abstract

How many ordered triples retain their heap value when cyclic words are read bit by bit?

On two bits the triple (1,0,1) gives 2 by cyclic addition and 0 by XOR. Count an ordered triple when its relabeled cyclic value x−y+z agrees with the XOR of its three relabeled words. Adjacent labelings are compatible when discarding the high bit commutes with relabeling.

**Theorem 1.1 (Sixfold bound for successive lifts).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_succ_le_six`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_succ_le_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At widths m, m+1 and m+2 assume both adjacent compatibilities and injectivity at the top. A preimage of a lifted word projects to a preimage at the middle width, so the finite middle map is also injective. The count at width m+2 is at most six times that at m+1, including the step from one to two bits. The first lift makes all eight middle-bit triples agree together or fail together. At the next lift the signed carry can agree with an affine Boolean function at at most six of the eight middle-bit triples. The three new input bits are free. Constant-zero labelings preserve every triple and have successive count ratio eight.

**Theorem 1.2 (A bound at the end of a finite tower).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_prefix_le`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_prefix_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose labelings at each width from zero through m+1, compatible on every adjacent pair and injective at the terminal width. At width m+1 at most 8 times 6 to the power m ordered triples agree. Each permutation at width one preserves all eight triples. Iterating the adjacent inequality needs only this finite prefix.

**Theorem 1.3 (Ordinary digits attain the bound at every width).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_digits`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_digits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity labeling of the binary words has exactly 8 times 6 to the power m agreements at width m+1. A surviving block has zero signed carry, and six of its middle-bit triples survive the next comparison. The first six counts are 8, 48, 288, 1728, 10368 and 62208.

Both truncation squares matter. At width three swap the labels 6 and 7, fix every other label, and lift the permutation to width four with the new bit unchanged. The upper square commutes, but the counts are 192 and 1344. For the other square, start with ordinary digits at width three, swap 0 and 8 at width four, and take ordinary digits at width five. The first square commutes, but the last two counts are 1600 and 10368.

The finite-tower optimum applies to relabelings respecting every low-bit quotient. The unrestricted optimum for arbitrary bijections in orders 32 and higher remains open. The book derives the two-bit count before stating the adjacent inequality, the finite-prefix bound and the sharp digit count. [Carry calculation and manuscript application](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7251694396)

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_digits`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_prefix_le`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement.agreementCount_succ_le_six`
