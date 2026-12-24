# Recovering the common tip from leg ranks

## Abstract

Span dimensions locate a shared line and allow endpoint rescaling in any ambient vector space.

**Theorem 1.1 (A shared nonzero direction).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.exists_common_tip`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.exists_common_tip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume each leg span has dimension two. Fix two distinct anchor legs. The sum of two distinct leg spans has dimension three whenever one leg is an anchor. The sum of three leg spans has dimension four whenever the triple contains both anchors. The one-dimensional intersection of the anchor spans supplies a nonzero vector in every leg span.

**Theorem 1.2 (Normalize the endpoint differences).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.exists_common_tip_rescaling`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.exists_common_tip_rescaling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjoining either endpoint of the first anchor to the second anchor span gives dimension three. For endpoints of every other leg, use the first anchor span. These ranks exclude each endpoint from the common tip line. Rescale each first endpoint by a nonzero factor to express it as the second endpoint plus a nonzero multiple of the common direction.

**Theorem 1.3 (The leg and transversal obstruction).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.ringChar_eq_two_of_leg_ranks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.ringChar_eq_two_of_leg_ranks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The all-second family is independent. A nontrivial relation on the normalized all-first family expresses a scalar multiple of the common tip as a combination of second endpoints. The scalar is nonzero by independence, so the common tip lies in their span. The four dependent transversals give the characteristic consequence in `D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.ringChar_eq_two_of_allB_switches`.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic.ringChar_eq_two_of_allB_switches`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.exists_common_tip`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.exists_common_tip_rescaling`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCommonTip.ringChar_eq_two_of_leg_ranks`
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic](MoralesCharacteristic.md)
