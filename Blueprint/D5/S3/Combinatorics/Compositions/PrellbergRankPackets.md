# Packets from balanced interval endpoints

## Abstract

Rank-preserving transport of labeled intervals into packets.

**Definition 1.1 (Transport and packet indices).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Within each residue class modulo the packet size m, match starts to exclusive ends by sorting the endpoints by rank and then by label. The prefix inequalities ensure each matched end is at or after its start. Thus the new lengths are nonnegative and divisible by m. The old and new active counts at each rank agree because their start and end multisets agree. Matching by active label order at that rank gives a bijection, and Euclidean division with the packet size indexes each transported vertex by its run, packet and offset.

**Theorem 1.2 (Rank in packet coordinates).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any original vertex mapped to label i, packet index b and offset j, its rank is start(i)+m b+j. The transport keeps the rank fixed, and the two indices recover the displacement from start(i).

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv_rank`
