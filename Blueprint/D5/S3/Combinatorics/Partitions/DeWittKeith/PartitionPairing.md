# PartitionPairing

## Abstract

PartitionPairing for the rank-parity conjecture for partitions into two part sizes.

**Definition 1.1 (Partition).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.Partition`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.Partition` (`✓ std3`).

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

A two-size partition has natural part sizes a > b > 0 and positive multiplicities m and k. Its weight is am+bk. Each such tuple is the decreasing-size representation used in Section 2.

**Definition 1.2 (Dyson rank).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.dyson`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.dyson` (`✓ std3`).

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

The Dyson rank is the integer a-m-k.

**Definition 1.3 (Proposed rank).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.rankTwo`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.rankTwo` (`✓ std3`).

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

The proposed rank is the integer a+b-2m-k.

**Theorem 1.4 (Conjugation).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.conjugate_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.conjugate_involutive` (`✓ std3`). ∎

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

Ferrers conjugation sends (a,b,m,k) to (m+k,m,b,a-b), preserves weight and is involutive. It gives the parity-class correspondence of Lemmas 1–3.

**Theorem 1.5 (Even classes).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.even_rank_classes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.even_rank_classes` (`✓ std3`). ∎

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For weights N congruent to 2 modulo 4 the proposed-even types are EOEE, OEOE, OEEO and the Dyson-even types are EEOE, EOEO, OEEO. The letters are ordered a,m,b,k. Table 1 lists the nonempty parity classes and their conjugation partners. Applying the rank formulas in Section 5 to those classes gives this classification.

**Theorem 1.6 (Factor pairs).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.twice_card_mod_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.twice_card_mod_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For odd M with 2M not a sum of two squares, twice the count of all-odd tuples of weight 2M with distinct multiplicities and multiplicity sum 2 modulo 4 is congruent modulo 4 to the divisor count of M when M is 1 modulo 4, and to zero otherwise. The reordered size–multiplicity swap has crossed fixed points indexed by unequal factor pairs. This extends the argument around Lemmas 7 and 8.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.Partition`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.conjugate_involutive`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.dyson`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.even_rank_classes`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.rankTwo`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/PartitionPairing.twice_card_mod_four`
