# Deletion parity for signed label lists

## Abstract

For an admissible list of length at least two, the number of deletions giving a positively alternating list is odd exactly when the list is alternating.

A list of length at least two with strictly increasing magnitudes and alternating signs has exactly one successful endpoint deletion. For a nonalternating admissible list, an adjacent defect survives every deletion outside its two positions. Either both positions repair it or neither does.

**Definition 1.1 (Label).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Label`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Label` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A positive natural magnitude with a Boolean sign.

**Definition 1.2 (Admissible).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Admissible`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Admissible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Magnitudes are nondecreasing and equal magnitudes have equal signs.

**Definition 1.3 (Alternating).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Alternating`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Alternating` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Magnitudes are strictly increasing and adjacent signs alternate.

**Definition 1.4 (Positively alternating).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.PositivelyAlternating`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.PositivelyAlternating` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The list is alternating and its first sign is positive.

**Definition 1.5 (Successful deletions).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successfulDeletions`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successfulDeletions` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The zero-based positions whose deletion leaves a positively alternating list.

**Theorem 1.6 (Mem successful deletions).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.mem_successful_deletions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.mem_successful_deletions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A successful position is in bounds and deleting it gives a positively alternating list.

**Definition 1.7 (Successful deletion count).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successfulDeletionCount`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successfulDeletionCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The number of successful deletions counted by position.

**Theorem 1.8 (Successful deletions eq empty or pair).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletions_eq_empty_or_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletions_eq_empty_or_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

For an admissible nonalternating list, the successful deletion set is empty or consists of two consecutive indices.

**Theorem 1.9 (Successful deletion count eq one).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletion_count_eq_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletion_count_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

An alternating list of length at least two has exactly one successful deletion.

**Theorem 1.10 (Successful deletion count odd iff).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletion_count_odd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletion_count_odd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

For an admissible list of length at least two, the successful deletion count is odd exactly when the list is alternating.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Admissible`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Alternating`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.Label`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.PositivelyAlternating`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.mem_successful_deletions`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successfulDeletionCount`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successfulDeletions`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletion_count_eq_one`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletion_count_odd_iff`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels.successful_deletions_eq_empty_or_pair`
