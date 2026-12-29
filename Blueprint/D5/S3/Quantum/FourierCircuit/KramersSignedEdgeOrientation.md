# Actual signed scalar edge orientations and compatible gauge realization

## Abstract

KramersSignedEdgeOrientation

The native module gives oriented real scalar profiles for the literal complex projected lines and a canonical Incident preserving signed covariance and nonnegative perpendicular offsets. Arbitrary chosen zero-offset directions are admitted, actual star reverses signed covariance, and the genuine compatible arbitrary-twist gauge realizes both chosen orientations simultaneously. The tournament argument and interval exclusions are separate written or certificate results.

**Theorem 1.1 (orientedProfile exists).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.orientedProfile_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.orientedProfile_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual projected affine line with unit direction admits a scalar orientation with nonnegative perpendicular offset, including zero offset.

**Theorem 1.2 (orientedRows exists).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.orientedRows_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.orientedRows_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both projected lines of a literal scaled physical row array admit chosen oriented scalar profiles.

**Theorem 1.3 (oriented covariance star).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.oriented_covariance_star`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.oriented_covariance_star` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transporting the oriented profiles under actual quaternion star negates the signed scalar covariance.

**Theorem 1.4 (canonical covariance).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.canonical_covariance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.canonical_covariance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical Incident constructed from chosen orientations has exactly their signed scalar covariance.

**Theorem 1.5 (rephase canonical twist).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.rephase_canonical_twist`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.rephase_canonical_twist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal common complex rephasing with the stated direction equations realizes the canonical oriented Incident with the chosen relative twist.

**Theorem 1.6 (oriented compatible attachment).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.oriented_compatible_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.oriented_compatible_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any chosen orientations of the two actual compatible scaled arrays are simultaneously realized as actual compatible canonical Incidents with a unit relative twist, including arbitrary zero-offset directions.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.canonical_covariance`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.orientedProfile_exists`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.orientedRows_exists`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.oriented_compatible_attachment`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.oriented_covariance_star`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersSignedEdgeOrientation.rephase_canonical_twist`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersArbitraryTwistIncidentBridge](KramersArbitraryTwistIncidentBridge.md)
