# Integer Gram checks and rational floor-sum margin for the dimension-ten witness.

## Abstract

Integer Gram checks and rational floor-sum margin for the dimension-ten witness.

**Definition 1.1 (gram).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.gram`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.gram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer dot product of two columns of one scaled basis.

**Definition 1.2 (orthogonalAt).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.orthogonalAt`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.orthogonalAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer column Gram matrix equals the square of the positive scale times the identity.

**Theorem 1.3 (alice_orthogonal).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.alice_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.alice_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every Alice basis satisfies the exact integer Gram matrix identity and positive scale requirement.

**Theorem 1.4 (bob_orthogonal).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.bob_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.bob_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every Bob basis satisfies the exact integer Gram matrix identity and positive scale requirement.

**Definition 1.5 (intDot).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.intDot`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.intDot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer dot product of the two proposed measurement columns.

**Definition 1.6 (numerator).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.numerator`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.numerator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The square of the integer column overlap.

**Definition 1.7 (denominator).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.denominator`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.denominator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Ten times the squared product of the integer basis scales.

**Definition 1.8 (precision).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.precision`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.precision` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lower rounding denominator is 10^16.

**Definition 1.9 (floorWeight).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.floorWeight`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.floorWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer floor of the winning branch probability multiplied by the precision.

**Definition 1.10 (rowBound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.rowBound`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.rowBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the floors on all five promised partners and their six winning outcome pairs.

**Theorem 1.11 (certificate_margin).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.certificate_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.certificate_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of the 16 even-vertex rows, each with five ordered partners, of winning branch floor weights is strictly greater than 80 times 469735133247 times 10000.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.alice_orthogonal`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.bob_orthogonal`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.certificate_margin`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.denominator`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.floorWeight`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.gram`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.intDot`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.numerator`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.orthogonalAt`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.precision`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Certificate.rowBound`
- Dependency: [D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Data](Data.md)
