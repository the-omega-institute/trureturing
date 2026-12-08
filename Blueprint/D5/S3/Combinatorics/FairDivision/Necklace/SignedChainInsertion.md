# One missing rank in a signed chain

## Abstract

The number of full north chains containing a missing-rank face is determined by the missing rank and the last coordinate.

For a missing interior rank, the neighbouring words differ in exactly two signed positions, giving two insertions. For a missing top rank, the final partial word gives zero extensions if the last coordinate is negative, two if it is positive, and one if it is unassigned.

These counts supply the face multiplicities in the hemisphere incidence argument.

**Definition 1.1 (Signed word).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.SignedWord`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.SignedWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A finite set of pairs of a coordinate and a Boolean sign.

**Definition 1.2 (Support).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.support`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.support` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The set of first coordinates occurring in the signed set.

**Definition 1.3 (Consistent).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Consistent`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Consistent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

At most one sign per coordinate.

**Definition 1.4 (Rank).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.rank`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.rank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The cardinality of the assigned coordinate set.

**Theorem 1.5 (Rank eq card).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.rank_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.rank_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

For a consistent word, the rank equals the number of signed pairs.

**Theorem 1.6 (Of subset).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.of_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.of_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Every subset of a consistent word is consistent.

**Theorem 1.7 (Gap iff exists insert).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.gap_iff_exists_insert`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.gap_iff_exists_insert` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Assume upper is consistent and lower is a subset of upper. Then lower is a subset of s, s is a subset of upper, and rank s equals rank lower plus one if and only if there exists a signed pair in upper outside lower whose insertion into lower gives s.

**Definition 1.8 (Partial north chain).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.PartialNorthChain`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.PartialNorthChain` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Nested consistent words of the indicated ranks with one positive rank missing and a positive last coordinate at the top whenever the top is present.

**Definition 1.9 (Before).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.before`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.before` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The rank immediately before the missing rank, with zero allowed.

**Definition 1.10 (After).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.after`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.after` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The rank immediately after a missing rank below the top.

**Definition 1.11 (Permitted).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Permitted`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Permitted` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A consistent word of the missing rank that nests with the given chain and satisfies the north condition when it fills the top.

**Definition 1.12 (Insertions).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.insertions`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.insertions` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The finite set of permitted words at the missing rank.

**Theorem 1.13 (Mem insertions).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.mem_insertions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.mem_insertions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Membership in the insertion set is the permitted insertion condition.

**Theorem 1.14 (Insertions eq image gap).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.insertions_eq_image_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.insertions_eq_image_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Below the top, the insertion set is the image of the difference of the neighbouring words under insertion into the lower word.

**Theorem 1.15 (Card insertions of lt).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_insertions_of_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_insertions_of_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A missing rank strictly below the top has exactly two insertions.

**Theorem 1.16 (Card insertions of top).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_insertions_of_top`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_insertions_of_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A missing top has zero, two or one insertions according as the last coordinate has negative sign, positive sign or is unassigned in the preceding word.

**Definition 1.17 (Rank index).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.RankIndex`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.RankIndex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The natural indices from zero through the given dimension.

**Definition 1.18 (North full chain).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.NorthFullChain`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.NorthFullChain` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Nested consistent signed words at every rank, with the last coordinate positive in the top word.

**Definition 1.19 (Extends).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Extends`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Extends` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A full north chain extends the partial chain if it agrees at each present rank.

**Definition 1.20 (Completion equiv).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.completionEquiv`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.completionEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Permitted insertions correspond bijectively to full north chains extending the given partial chain.

**Theorem 1.21 (Card completions).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_completions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_completions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The cardinality of full north-chain extensions is two below the top, with the stated last-coordinate count at the top.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Consistent`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Extends`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.NorthFullChain`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.PartialNorthChain`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.Permitted`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.RankIndex`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.SignedWord`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.after`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.before`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_completions`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_insertions_of_lt`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.card_insertions_of_top`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.completionEquiv`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.gap_iff_exists_insert`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.insertions`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.insertions_eq_image_gap`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.mem_insertions`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.of_subset`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.rank`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.rank_eq_card`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion.support`
