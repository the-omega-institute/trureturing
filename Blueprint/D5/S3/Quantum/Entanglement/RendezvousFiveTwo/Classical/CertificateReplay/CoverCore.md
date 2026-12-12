# Sound pruned enumeration of dense selection masks by additive bit weights.

## Abstract

Sound pruned enumeration of dense selection masks by additive bit weights.

**Definition 1.1 (score).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.score`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.score` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the additive score of a bit pattern against the ordered pairs of bit weights.

**Definition 1.2 (maxScore).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.maxScore`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.maxScore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the coordinatewise maximum of the two possible weights.

**Definition 1.3 (candidates).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.candidates`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.candidates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Enumerate candidate bit patterns, pruning a prefix only when its maximum possible score is below the target.

**Theorem 1.4 (candidates_complete).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.candidates_complete`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.candidates_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every in-range bit pattern meeting the target occurs in the pruned candidate enumeration.

**Definition 1.5 (weights).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.weights`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.weights` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each Bob selection bit, the selected contribution is 32 times its degree into Alice’s selection and the unselected contribution is 37.

**Definition 1.6 (threshold).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.threshold`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.threshold` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The dense-meeting inequality corresponds to the threshold 37 times the sum of Alice’s selection size and ten.

**Theorem 1.7 (dense_candidates).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.dense_candidates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.dense_candidates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every Bob mask satisfying the dense condition is in the pruned enumeration for the Alice mask.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.candidates`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.candidates_complete`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.dense_candidates`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.maxScore`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.score`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.threshold`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore.weights`
- Dependency: [D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalCertificate](../RendezvousClassicalCertificate.md)
