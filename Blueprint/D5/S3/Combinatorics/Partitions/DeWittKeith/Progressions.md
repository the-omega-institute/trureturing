# Progressions

## Abstract

Progressions for the rank-parity conjecture for partitions into two part sizes.

**Definition 1.1 (Progressions).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.Progression`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.Progression` (`✓ std3`).

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

The five cases correspond respectively to (16,14), (36,30), (72,42), (196,70), (252,114). The progression parameter is an arbitrary natural number.

**Definition 1.2 (Weight).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.weight`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.weight` (`✓ std3`).

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

The five weight functions are 16n+14, 36n+30, 72n+42, 196n+70 and 252n+114.

**Definition 1.3 (Rank count).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.rankCount`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.rankCount` (`✓ std3`).

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For any integer-valued rank, rankCount counts the weight-N tuples with integer remainder modulo two equal to the chosen element of Fin 2.

**Definition 1.4 (Claim).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.ConjectureOne`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.ConjectureOne` (`✓ std3`).

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For every natural n, every progression p and every residue r in Fin 2, the proposed-rank count is zero modulo four. The Dyson-rank count is zero modulo four for the four progressions other than 16n+14. This is exactly the numbered Conjecture 1, Section 5, page 8.

**Theorem 1.5 (Divisor congruences).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.divisor_congruences`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.divisor_congruences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For the four progressions other than 16n+14 the divisor count and sum of positive divisors of the half-weight are both divisible by four. The half-weight is pq with p equal to 3 or 7, prime to q, and q nonsquare.

**Theorem 1.6 (Swap contribution).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.swapContribution_mod_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.swapContribution_mod_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

The all-odd exchange contribution is divisible by four on all five progressions. In the first case M is 3 modulo four, and otherwise the divisor congruence supplies the result.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.ConjectureOne`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.Progression`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.divisor_congruences`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.rankCount`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.swapContribution_mod_four`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions.weight`
- Dependency: [D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing](PartitionPairing.md)
