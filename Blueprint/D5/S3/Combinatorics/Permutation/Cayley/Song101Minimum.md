# Minimum insertion for 1121 avoidance

## Abstract

Minimum insertion for 1121 avoidance

**Theorem 1.1 (The 1121 recurrence at fixed grade).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Minimum.count1121_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Minimum.count1121_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

At output length n + 2 and exact maximum k + 1, removing all s occurrences of the minimum and lowering each remaining rank by one leaves an order-preserving subsequence that avoids 1121 at exact maximum k. The fiber above a surviving word of length p is the disjoint sum of multisets of orders zero through min(s, 2), using the minimum-insertion equivalence for the split (2, 1).

The size of this fiber is p + 1 when s = 1. For s ≥ 2 it is p + 1 plus binomial(p + 1, 2). Subtracting consecutive length sums gives the three recurrence terms. Song §5 and the prior ordinary-word insertion analysis concern the same structural constraint on the minimum block.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Minimum.count1121_recurrence`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1015](Song1015.md)
