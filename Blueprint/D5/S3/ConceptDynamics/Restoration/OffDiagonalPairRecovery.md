# Recovering labels from distinct positions

## Abstract

Two distinct first g labels are recoverable from their second g labels exactly when the designated set consists of two positions with equal f labels and distinct allowed g labels, each occurring once in the entire carrier.

A legal pair has its first position in the designated set and its second position anywhere in the carrier, distinct from the first. The second label under the map g must avoid a fixed forbidden value. A recoverable pair has a first label under f common to all legal pairs. Its observed second label under g determines its first label under g.

**Theorem 1.1 (Two distinct recovered labels).**

Lean statement: `D5/S3/ConceptDynamics/Restoration/OffDiagonalPairRecovery.two_readouts_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Restoration/OffDiagonalPairRecovery.two_readouts_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two recoverable pairs have distinct first g labels, their first positions form the designated set, have equal f labels, and have distinct allowed g labels. Each of these g labels belongs to just one position in the entire carrier. The given pairs and all recoverable pairs are the two opposite orderings. Conversely these conditions give both recoverable pairs.

The two orders share the first f label. Each observed second g label selects the other position's g label. The argument applies to arbitrary carriers and does not require the designated set or the label set to be finite.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Restoration/OffDiagonalPairRecovery.two_readouts_iff`
