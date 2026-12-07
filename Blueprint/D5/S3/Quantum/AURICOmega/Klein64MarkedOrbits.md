# Signed marked Klein64 conjugacy classes

## Abstract

The cardinalities of the signed simultaneous-conjugacy quotients of native marked Klein pairs.

The marking orders the odd vertical gate A and the even horizontal gate B. Their factors are signed Hurwitz units acting on real unit quaternions. A change of frame uses a single native gate to conjugate both members of the pair. The Boolean parameter is false for orientation-preserving frames and true for the full group. The count statements formalize the corresponding columns in §39.11.2 of the book. https://github.com/the-omega-institute/trureturing-books/blob/b3ae686bb24250e13e96335db262bdf6eb679ced/books/quantum-geometry/en/ch39-s41-octarcon-klein64-master-blueprint-and-holographic-dissector.md#thm-ch39-klein64-marked-conjugacy

**Theorem 1.1 (Signed marked orbits).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64MarkedOrbits.signed_marked_orbit_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64MarkedOrbits.signed_marked_orbit_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed relation requires A B A⁻¹ B to be the identity operator. There are 44 classes under even frames and 32 under all native frames.

Conjugation by B(1,x) takes a vertical gate A(x,y) to A(1,xy). The horizontal gate then has factors u and ±u⁻¹, and u commutes with xy. Even frames conjugate the signed throat and the horizontal label together. Odd frames also invert the horizontal label. Both preserve the horizontal sign, which doubles each number of normal-form classes.

The finite certificate gives a key and a move to a representative for each normal form. Every allowed move preserves the key. Each key has a representative, so the keys are in bijection with the classes.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64MarkedOrbits.signed_marked_orbit_count`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames](Klein64SignedNormalFrames.md)
