# Reduction of each residual win bound to the sound best-response replay.

## Abstract

Reduction of each residual win bound to the sound best-response replay.

**Definition 1.1 (admissibleChoice).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.admissibleChoice`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.admissibleChoice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At a selected Bob input the destination must be zero. Otherwise enumerate every legal nonzero destination.

**Theorem 1.2 (admissibleChoice_cover).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.admissibleChoice_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.admissibleChoice_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any legal Bob table realising the given selection mask chooses one of the admissible destinations at every input.

**Definition 1.3 (hintedCheck).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.hintedCheck`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.hintedCheck` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Check the captured wins count and replay the residual rows in the chosen party order with the remaining win budget.

**Theorem 1.4 (hintedCheck_sound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.hintedCheck_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.hintedCheck_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any two legal deterministic tables realising the selected masks have at most 36 wins if their hinted residual check succeeds.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.admissibleChoice`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.admissibleChoice_cover`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.hintedCheck`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.hintedCheck_sound`
- Dependency: [D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalCertificate](../RendezvousClassicalCertificate.md)
