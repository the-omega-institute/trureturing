# Recovery from the minimum split

## Abstract

Cutting at one gives invertible ordered factors and the constraints on their two alphabets.

**Theorem 1.1 (Recovery from the minimum split).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Permutations/MinimumSplit.joinMin_splitMin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Permutations/MinimumSplit.joinMin_splitMin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cut a permutation at one. Retain the disjoint factor alphabets and standardize each factor. The split data include the cross-factor ascent condition. Restoring the alphabets and reinserting one recovers the permutation.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Permutations/MinimumSplit.joinMin_splitMin`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Permutations/Standardization](Standardization.md)
