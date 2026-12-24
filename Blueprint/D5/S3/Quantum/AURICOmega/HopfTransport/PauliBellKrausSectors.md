# Bell XOR sectors of a finite Kraus family

## Abstract

Resolve each Kraus operator by the XOR of the Bell input and output labels.

**Theorem 1.1 (Born probabilities and Pauli weights under the sector decomposition).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors.bell_kraus_sector_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors.bell_kraus_sector_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite Kraus family and a pair of Bell labels. The component with their input-output XOR preserves the original Born transition. The other components give zero for that transition.

Removing a sector's displacement by a Pauli word gives an operator diagonal in the Bell basis. Its squared amplitudes determine the sector Gram operator, and their character transform gives the same-displacement Pauli weights. If the family is trace preserving, its sector components are trace preserving in aggregate, and the squared amplitudes at each Bell input sum to one.

**Theorem 1.2 (Construct Kraus operators from Bell amplitude profiles).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors.bell_diagonal_kraus_synthesis`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors.bell_diagonal_kraus_synthesis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give every Kraus operator a real diagonal profile in the Bell basis and a Pauli word that shifts its output. The synthesized family is trace preserving when the sum of squared amplitudes is one at every input.

The Born transition selects the profiles whose Pauli shift connects the given labels. The normalized Pauli weights are the corresponding squared Bell-character means.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors.bell_diagonal_kraus_synthesis`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors.bell_kraus_sector_decomposition`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell](PauliCouplingBiasedBell.md)
- Dependency: [D5/S3/Quantum/PureState/PureStateHandshake](../../PureState/PureStateHandshake.md)
