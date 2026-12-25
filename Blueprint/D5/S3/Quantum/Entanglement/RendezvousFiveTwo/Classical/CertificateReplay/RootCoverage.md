# Complete coverage of dense normal ordered mask pairs.

## Abstract

Complete coverage of dense normal ordered mask pairs.

**Definition 1.1 (caseList).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.caseList`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.caseList` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicit list of dense normal Bob masks for each representative Alice mask.

**Definition 1.2 (reject).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.reject`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.reject` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Check the proposed decrease of the ordered pair key, or the membership of the pair in the case list.

**Theorem 1.3 (reject_sound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.reject_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.reject_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a normal pair, a successful rejection check forces its Bob mask to belong to the case list.

**Definition 1.4 (checkCandidates).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.checkCandidates`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.checkCandidates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Replay all proposed normality steps for a candidate list.

**Theorem 1.5 (checkCandidates_sound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.checkCandidates_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.checkCandidates_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a normal pair represented among the checked candidates, the Bob mask occurs in the case list.

**Theorem 1.6 (root_covered).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.root_covered`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.root_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every dense normal pair whose Alice mask is a representative has its Bob mask in the case list.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.caseList`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.checkCandidates`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.checkCandidates_sound`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.reject`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.reject_sound`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/RootCoverage.root_covered`
- Dependency: [D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore](CoverCore.md)
