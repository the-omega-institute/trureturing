# DysonTransfer

## Abstract

DysonTransfer for the rank-parity conjecture for partitions into two part sizes.

**Definition 1.1 (Valuation swap).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.valuationSwap`

*Formalization.* `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.valuationSwap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

The valuation swap exchanges the powers of two between size and multiplicity within each of the two rows of the OEOE class, transporting it injectively into EOEO. This formalizes the correspondence in the proof of Lemma 9.

**Theorem 1.2 (Complement cardinality).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.twice_card_valuationSwapComplement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.twice_card_valuationSwapComplement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For odd M, twice the complement cardinality of the valuation swap in EOEO at weight 2M plus the number of divisors of M equals the sum of its divisors. The complement is indexed by positive divisor splits.

**Theorem 1.3 (Lemma nine).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.lemmaNine`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.lemmaNine` (`✓ std3`). ∎

*Citation.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For odd M, twice the EOEO count at 2M plus the divisor count of M equals twice the OEOE count plus the divisor sum of M. This is Lemma 9, expressed without division.

**Theorem 1.4 (Dyson difference).**

Lean statement: `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.dyson_even_eq_rankTwo_even_add_divisor_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.dyson_even_eq_rankTwo_even_add_divisor_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eli R. DeWitt, William J. Keith (2025). *Combinatorial proof of a congruence for partitions into two sizes of part*. DOI: [10.48550/arXiv.2507.13566](https://doi.org/10.48550/arXiv.2507.13566). URL: <https://arxiv.org/abs/2507.13566v1>.

*Commentary.*

For odd M the Dyson-even count at weight 2M equals the proposed-even count plus the divisor sum of M minus its divisor count, with the equality in the integers. This follows from the class counts and Lemma 9.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.dyson_even_eq_rankTwo_even_add_divisor_difference`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.lemmaNine`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.twice_card_valuationSwapComplement`
- Truth anchor: `D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer.valuationSwap`
- Dependency: [D5/S3/Combinatorics/Partitions/DeWittKeith/Progressions](Progressions.md)
