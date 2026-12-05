# Checked rows, legal root destinations and split law for residual case (63,960).

## Abstract

Checked rows, legal root destinations and split law for residual case (63,960).

**Definition 1.1 (initialRows).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.initialRows`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.initialRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal rows of the residual best-response problem for masks 63 and 960.

**Definition 1.2 (choices).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.choices`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.choices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal legal Bob destination choices for mask 960.

**Theorem 1.3 (initialRows_eq).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.initialRows_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.initialRows_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal initial rows equal the rows obtained from the original residual construction at masks 63 and 960.

**Theorem 1.4 (choices_eq).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.choices_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.choices_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal choices equal the admissible choices from mask 960.

**Theorem 1.5 (count_eq).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.count_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exactly 12 wins are captured at the selected meeting vertex for masks 63 and 960.

**Theorem 1.6 (split_sound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.split_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.split_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When every allowed root branch passes, the replay at that root split passes.

**Theorem 1.7 (root_choices).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.root_choices`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.root_choices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The allowed destinations at Bob input 3 are 1, 2, 5, 6, 7, 9, 10, 11 and 15.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.choices`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.choices_eq`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.count_eq`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.initialRows`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.initialRows_eq`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.root_choices`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.split_sound`
- Dependency: [D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore](ResidualCore.md)
