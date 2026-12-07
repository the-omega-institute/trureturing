# Strict odd-weight parity bias in Convention (A)

## Abstract

At every odd weight above fifteen, the distinct lower-even family is larger.

**Definition 1.1 (The two partition families).**

Lean statement: `D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.PublishedFamily`

*Formalization.* `D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.PublishedFamily` (`✓ std3`).

*Citation.* Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, Manjil P. Saikia (2026). *Inequalities and Parity Biases Involving Partitions with Parts Separated by Parity*. DOI: [10.48550/arXiv.2611.38934](https://doi.org/10.48550/arXiv.2611.38934). URL: <https://arxiv.org/abs/2611.38934v1>.

*Commentary.*

For a natural weight n and lower parity zero or one, P(p,n) is the set of Mathlib partitions of n with no part equal to one. The parts of parity p are distinct and nonempty, and each is strictly smaller than every part of the opposite parity. The upper block is unrestricted in multiplicity and may be empty.

**Theorem 1.2 (Conjecture 10.1 at odd weight).**

$$\forall n \in \mathbb{N},\; Odd\left(n\right) \to \left(\left(15 < n\right) \to \left(card\left(P\left(1, n\right)\right) < card\left(P\left(0, n\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.published` (`✓ std3`). ∎

*Resolves.* `Problems/alanazi-et-al-2026-odd-a-partition-parity` (proved) by `D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.published`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alanazi-et-al-2026-odd-a-partition-parity","declaration_gid":"D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.published","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, Manjil P. Saikia (2026). *Inequalities and Parity Biases Involving Partitions with Parts Separated by Parity*. DOI: [10.48550/arXiv.2611.38934](https://doi.org/10.48550/arXiv.2611.38934). URL: <https://arxiv.org/abs/2611.38934v1>.

*Commentary.*

At weight twice m plus one, fixed-block gap bijections give the coefficients of the two counts. Pairing consecutive lengths yields nonnegative groups after the first. Each group absorbs its pure-odd boundary deficit by a surplus from its even length. The second group gives strictness after the first group's contribution at m at least eight, with the third group supplying the extra unit at eleven.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.PublishedFamily`
- Truth anchor: `D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity.published`
- Dependency: [D5/S3/Combinatorics/Partitions/AlanaziOddPartitionGaps](AlanaziOddPartitionGaps.md)
