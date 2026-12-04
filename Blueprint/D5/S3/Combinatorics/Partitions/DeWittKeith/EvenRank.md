# EvenRank

## Abstract

EvenRank for the rank-parity conjecture for partitions into two part sizes.

**Theorem 1.1 (Even class count).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_count_by_classes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_count_by_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

At N congruent to 2 modulo 4, the proposed-even count is twice the sum of the OEOE count and the OEEO subclass in which the second product is 2 modulo 4. The class correspondence uses DeWitt–Keith Lemmas 1–3 and Table 1.

**Definition 1.2 (Size doubling).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.sizeDoublingEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.sizeDoublingEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

The OEOE class is bijective to the disjoint union of the distinguished EOOE and OEEO subclasses by doubling the size in the row with product 2 modulo four and halving its multiplicity. The inverse excludes equal sizes. This realizes the doubling argument of Lemma 6.

**Theorem 1.3 (Even count).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

At every N congruent to 2 modulo four, the proposed-even count equals twice the all-odd swap-domain count plus four times the distinguished OEEO subclass count.

**Theorem 1.4 (Even congruence).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_mod_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_mod_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For every n in the naturals and every one of the five progressions the proposed-even rank count is divisible by four.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_count`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_count_by_classes`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.rankTwo_even_mod_four`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank.sizeDoublingEquiv`
- Dependency: [D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions](Progressions.md)
