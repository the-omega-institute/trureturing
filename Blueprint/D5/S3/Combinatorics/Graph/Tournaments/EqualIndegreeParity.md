# The optimal exponential base for equal-indegree-parity subsets

## Abstract

The explicit parity tournament rules out every smaller positive exponential base in Sikora and Kuc’s Question 9.2(c).

**Definition 1.1 (The full powerset count).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.equalParitySubsets`

*Formalization.* `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.equalParitySubsets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The tournament on Fin N orients edges from smaller to larger for equal label parity and from larger to smaller for unequal label parity. A set is counted when all its vertices have the same parity of induced indegree. The full powerset filter includes the empty set.

**Theorem 1.2 (Fibonacci lower bound at every odd order).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.fib_sub_one_le_card_equalParitySubsets`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.fib_sub_one_le_card_equalParitySubsets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each odd natural N the count is at least F(N − 1). For N ≥ 3, the cumulative sums of an odd composition of N − 1 alternate in parity and give an odd-sized regular induced tournament. Consecutive differences recover the composition. At N = 1 the claimed lower bound is F(0) = 0.

**Theorem 1.3 (Sikora and Kuc Question 9.2(c) proved).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow` (`✓ std3`). ∎

*Resolves.* `Problems/sikora-kuc-tournament-indegree-parity` (proved) by `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sikora-kuc-tournament-indegree-parity","declaration_gid":"D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora and Piotr Kuc (2026). *A parity identity for tournaments and the inducibility of carousels*. DOI: [10.48550/arXiv.2612.14000](https://doi.org/10.48550/arXiv.2612.14000). URL: <https://arxiv.org/abs/2612.14000v1>.

*Commentary.*

For every real base b with 0 < b < φ and every real C, there exists an odd natural N ≥ 3 at which this explicit tournament has more than C bᴺ counted subsets. Corollary 1.2 of Sikora and Kuc, arXiv:2612.14000v1, gives the universal upper bound 2φᴺ − 1. Together these bounds answer Question 9.2(c) affirmatively.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.equalParitySubsets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity.fib_sub_one_le_card_equalParitySubsets`
- Dependency: [D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth](EqualIndegreeParity/FibGrowth.md)
- Dependency: [D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions](EqualIndegreeParity/OddCompositions.md)
- Dependency: [D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity](EqualIndegreeParity/Parity.md)
