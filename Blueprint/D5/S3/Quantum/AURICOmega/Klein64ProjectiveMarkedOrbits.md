# Projective marked Klein64 conjugacy classes

## Abstract

The cardinalities of the projective simultaneous-conjugacy quotients of native marked Klein pairs.

The marking orders the odd vertical gate A and the even horizontal gate B. Their factors are signed Hurwitz units acting on real unit quaternions. A change of frame uses a single native gate to conjugate both members of the pair. The Boolean parameter is false for orientation-preserving frames and true for the full group. The count statements formalize the corresponding columns in §39.11.2 of the book. https://github.com/the-omega-institute/trureturing-books/blob/b3ae686bb24250e13e96335db262bdf6eb679ced/books/quantum-geometry/en/ch39-s41-octarcon-klein64-master-blueprint-and-holographic-dissector.md#thm-ch39-klein64-marked-conjugacy

**Theorem 1.1 (Projective marked orbits).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits.projective_marked_orbit_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits.projective_marked_orbit_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The projective relation allows the marked word to act as either the identity or its global negative. Each generator is identified with its own global negative. There are 14 classes under even frames and 11 under all native frames.

Normalization leaves two projective labels whose quaternion products agree up to sign. Even frames simultaneously conjugate the labels, and odd frames also invert the horizontal label. The finite certificate checks these actions on all compatible pairs and exhibits a move from each pair to the representative of its key.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits.projective_marked_orbit_count`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64MarkedOrbits](Klein64MarkedOrbits.md)
