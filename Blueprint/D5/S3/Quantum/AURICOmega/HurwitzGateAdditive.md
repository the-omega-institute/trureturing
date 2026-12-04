# Additive readings of signed Hurwitz gates

## Abstract

The universal abelian additive reading of the signed Hurwitz gate relations is the pair of cyclic turns.

**Theorem 1.1 (Every additive reading factors uniquely through the two turns).**

Lean statement: `D5/S3/Quantum/AURICOmega/HurwitzGateAdditive.additiveReading_iff_existsUnique_turnFactor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HurwitzGateAdditive.additiveReading_iff_existsUnique_turnFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A gate acts by left and right Hurwitz factors on rational quaternions. A reading into an abelian group is additive if every ordered two-gate word with the same full signed action as a native gate has the sum of the two readings.

The inverse of each gate is native. Each gate and its inverse are squares of one another, so their readings are negatives and each is killed by three. For any gate, four signed relations give four vanishing sums over triples of gates, after replacing each target with its inverse. Two sums on each side have the same five auxiliary terms. Cancelling these terms makes the reading equal to that of the representative of its turn pair.

The two cyclic turns add under each signed relation. The turn pairs (1,1) and (1,-1) form a basis over the field of three elements. Their negatives account for the other gate phases. Any two independent choices of values killed by three therefore extend uniquely via an additive homomorphism from the product of the two cyclic groups. Every reading into a torsion-free abelian group is zero.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HurwitzGateAdditive.additiveReading_iff_existsUnique_turnFactor`
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](HurwitzGateRelation.md)
