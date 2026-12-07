# Exact three-state connector transfer for literal directed diamond necklaces

## Abstract

Exact three-state connector transfer for literal directed diamond necklaces

**Theorem 1.1 (The four literal exit labels).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer.normalized_return`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer.normalized_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each of the 64 physical tile states, incoming and outgoing raw ports are related by one of three explicit permutations. The statement uses the original open tile classes and normalizes both directions of the right twist.

**Theorem 1.2 (The closed connector count).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer.connector_cycle_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer.connector_cycle_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal eight-entry graphs for two joined return states furnish exact directed traces and component certificates. The list induction counts connector cycles exactly: two per cap if a cap occurs, otherwise four or two according to through-swap parity. Internal tile cycles are excluded. This does not yet assert the physical whole-necklace composition theorem or the sampler PGF.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer.connector_cycle_count`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer.normalized_return`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondSeamQuotient](LiteralDiamondSeamQuotient.md)
