# ConjectureOne

## Abstract

ConjectureOne for the rank-parity conjecture for partitions into two part sizes.

**Theorem 1.1 (Total congruences).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.total_mod_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.total_mod_four` (`✓ std3`). ∎

*Citation.* William J. Keith (2016). *Partitions into a small number of part sizes*. DOI: [10.48550/arXiv.1502.00366](https://doi.org/10.48550/arXiv.1502.00366). URL: <https://arxiv.org/abs/1502.00366v4>.

*Commentary.*

On each of the five progressions and every natural n the number of two-size partitions is divisible by four. Keith Theorem 1 gives the four progressions other than 16n+14 and Theorem 5 gives 16n+14. Here the residue obstructions and the exact doubling of positive norm representations supply a combinatorial proof.

**Theorem 1.2 (Conjecture one).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne` (`✓ std3`). ∎

*Resolves.* `Problems/dewitt-keith-rank-parity-conjecture-one` (proved) by `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dewitt-keith-rank-parity-conjecture-one","declaration_gid":"D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Acknowledgement.* William J. Keith (2016). *Partitions into a small number of part sizes*. DOI: [10.48550/arXiv.1502.00366](https://doi.org/10.48550/arXiv.1502.00366). URL: <https://arxiv.org/abs/1502.00366v4>.

*Commentary.*

For every n at least zero, the counts in each of the two parity classes of the proposed rank are divisible by four on 16n+14, 36n+30, 72n+42, 196n+70 and 252n+114. The same conclusion holds for Dyson’s rank on 36n+30, 72n+42, 196n+70 and 252n+114. Lemma 9 gives the EOEO–OEOE class difference. Conjugation turns twice that difference into the Dyson-even count minus the proposed-even count. Subtracting each even count from the unrefined total gives the corresponding odd count. The separate residue-zero observation following the numbered conjecture is outside this result.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.total_mod_four`
- Dependency: [D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer](DysonTransfer.md)
- Dependency: [D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank](EvenRank.md)
- Dependency: [D5/S3/Combinatorics/Partitions/DeWittKeith/NormParity](NormParity.md)
