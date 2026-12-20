# A negative shared within-sector profile obstructs physical two-plus-two transport

## Abstract

A negative shared within-sector profile obstructs physical two-plus-two transport

**Theorem 1.1 (Opposite physical Bloch triangles are conjugates).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.opposed_trip_conjugate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.opposed_trip_conjugate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two Bloch-pair sums are proportional, so the opposite triangle determinants are negatives. The real parts stay equal. Individual sector triples need not be real.

**Theorem 1.2 (One matched sector below half excludes the strict physical block).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.pauli_negative_match_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.pauli_negative_match_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With both within-block probabilities equal in a sector whose cross probability is below one half, its nonzero oriented triangle is purely imaginary. Conjugate matching of the three cyclic transports then forces cube-real-part constraints in the other sectors. Exact Born norms, three-dimensional Gram rank and flatness contradict both possible positive-shift patterns. The hypotheses retain the signed-plus paired transport condition.

**Theorem 1.3 (The literal oriented overlaps force the within-pair edge to be degenerate).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.literal_cross_overlaps_force_internal_degeneracy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.literal_cross_overlaps_force_internal_degeneracy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two crossed Born profiles and class-flipped triangle equations force the crossed factors to agree in orientation. Opposite Pauli triangles conjugate each other, hence the internal edge has zero imaginary part. The common-C3 Galois chart input remains explicit; there is no unrestricted MUB6 claim.

**Theorem 1.4 (An odd product of crossing orientations is impossible).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.actual_odd_orientation_excludes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.actual_odd_orientation_excludes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For equal ordered crossing Born data, exact physical rank, and the four unflipped opposed triangle equations, a negative product of actual imaginary crossing factors cannot occur. No sector field or externally assumed Galois flip is used.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.actual_odd_orientation_excludes`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.literal_cross_overlaps_force_internal_degeneracy`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.opposed_trip_conjugate`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch.pauli_negative_match_impossible`
