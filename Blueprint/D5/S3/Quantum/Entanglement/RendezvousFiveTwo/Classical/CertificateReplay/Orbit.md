# Complete descent coverage of all ten-bit selection masks.

## Abstract

Complete descent coverage of all ten-bit selection masks.

**Definition 1.1 (checkStep).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.checkStep`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.checkStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Check the proposed representative-membership or strictly decreasing transposition step.

**Theorem 1.2 (stepSound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.stepSound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.stepSound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A successful step either establishes membership in the representatives or supplies a strictly decreasing transposition.

**Definition 1.3 (chunk).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.chunk`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.chunk` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Check a finite block of the ten-bit masks against its proposed descent steps.

**Theorem 1.4 (orbit_cover).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.orbit_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.orbit_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every ten-bit mask is a representative or has a strictly decreasing transposition.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.checkStep`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.chunk`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.orbit_cover`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Orbit.stepSound`
- Dependency: [D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalCertificate](../RendezvousClassicalCertificate.md)
