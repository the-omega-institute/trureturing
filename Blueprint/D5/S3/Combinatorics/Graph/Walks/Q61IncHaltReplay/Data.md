# Decoding and joining increment–halt replay chunks

## Abstract

Decode packed quadratic frontier pairs and compose checked intervals.

Each encoded pair holds two three-coordinate scores over the integral quadratic ring. An encoded hint proposes a bucket index for the checker to verify.

**Theorem 1.1 (Hint slots match compiler branch order).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.concreteLabelOrder`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.concreteLabelOrder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each phase the slot mapping agrees with the full enumeration of outgoing branches.

**Theorem 1.2 (Consecutive checked intervals join).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.checkChunk_join`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.checkChunk_join` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two accepted intervals that meet at an index give acceptance of their concatenation.

**Theorem 1.3 (Complete buckets imply the original layer verdict).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.checkLayer_of_chunks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.checkLayer_of_chunks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The decoded point lookups agree with the materialized frontiers used by the layer checker.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.checkChunk_join`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.checkLayer_of_chunks`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data.concreteLabelOrder`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate](../Q61IncHaltLossCertificate.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth00](Depth00.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth01](Depth01.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth02](Depth02.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth03](Depth03.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth04](Depth04.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth05](Depth05.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth06](Depth06.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth07](Depth07.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth08](Depth08.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth09](Depth09.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth10](Depth10.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth11](Depth11.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth12](Depth12.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth13](Depth13.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth14](Depth14.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth15](Depth15.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth16](Depth16.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth17](Depth17.md)
