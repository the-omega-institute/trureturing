# The dimension-ten rational projective quantum strategy and its certified winning probability.

## Abstract

The dimension-ten rational projective quantum strategy and its certified winning probability.

**Definition 1.1 (bellDensity).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.bellDensity`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.bellDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The trace-one projector onto the maximally entangled vector of dimension ten, with entries one tenth between diagonal index pairs and zero elsewhere.

**Definition 1.2 (strategy).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.strategy`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.strategy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A quantum strategy in the published game with two Fin 10 local spaces, a shared maximally entangled state and local measurements by the exact rational column projectors. For odd inputs both parties toggle coordinate 2 before choosing the corresponding even basis.

**Theorem 1.3 (rank_one_projectors).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.rank_one_projectors`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.rank_one_projectors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* C. Wang (2026). *Quantum-assisted rendezvous on hypercubes: a quantum Bernoulli noise approach*. URL: <https://arxiv.org/abs/2610.12949v1>.

*Commentary.*

Every effect of either local measurement is a rank-one idempotent. The QStrategy fields also certify positivity and completeness.

**Theorem 1.4 (result).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* C. Wang (2026). *Quantum-assisted rendezvous on hypercubes: a quantum Bernoulli noise approach*. URL: <https://arxiv.org/abs/2610.12949v1>.

*Commentary.*

The value of strategy.prob is strictly greater than 469735133247/10^12. The winning probability is the square of the column overlap divided by ten. Each winning probability is bounded below using its integer floor at precision 10^16. Both parity classes have 80 ordered promised inputs and identical winning labels under toggling coordinate 2.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.bellDensity`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.rank_one_projectors`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.result`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.strategy`
- Dependency: [D5/S3/Quantum/Entanglement/HypercubeRendezvousQuantumGap](../HypercubeRendezvousQuantumGap.md)
- Dependency: [D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate](Certificate.md)
