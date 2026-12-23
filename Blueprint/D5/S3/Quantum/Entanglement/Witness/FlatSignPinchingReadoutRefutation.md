# What diagonal readings and purity miss in a two-by-four state

## Abstract

Flat signed preparations with equal diagonal and trace purity have different first-cut positivity.

**Definition 1.1 (The computational basis).**

Lean statement: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.Site`

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.Site` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each of the eight basis addresses is a triple of bits. The first bit labels the two rows, and the last two label the four columns.

**Definition 1.2 (The half-pinched matrix).**

Lean statement: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.world`

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.world` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A bit specifies a sign, with false encoding +1 and true encoding −1. For the resulting column s, the normalized pure state is ssᵀ/8. Erasing its off-diagonal entries gives I/8. Their equal mixture is Ω = (I + ssᵀ)/16.

**Definition 1.3 (Trace purity).**

Lean statement: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.purity`

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.purity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a rational matrix M, the purity readout is the sum of MᵢⱼMⱼᵢ over all 64 ordered pairs. This equals the trace of its square.

**Definition 1.4 (Partial transpose on the first bit).**

Lean statement: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.firstTranspose`

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.firstTranspose` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entry at ((a,u),(b,v)) of the partial transpose is M at ((b,u),(a,v)). The two-bit addresses u and v stay in their original positions.

**Definition 1.5 (The rational quadratic-form test).**

Lean statement: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.positiveCut`

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.positiveCut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first partial transpose of the half-pinched matrix must have nonnegative quadratic form on every rational vector of length eight.

**Definition 1.6 (Proposed identifiability).**

Lean statement: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.claim`

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any two choices of eight signs, assume all eight diagonal readings agree pairwise and the trace purities agree. The proposed implication says that the first-cut quadratic-form test then has the same outcome.

**Theorem 1.7 (Two preparations with identical readings).**

Lean statement: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take s with two rows ++++ and ++++, and t with rows ++++ and ++−−. Each diagonal entry is 1/8 and the common purity is 11/32. For s, sixteen times the quadratic form equals the square of the sum of coordinates plus the sum of their squares. For t, evaluate the partially transposed matrix on the vector with rows ++−− and −−−−. Its quadratic form is −3/2. Thus the sign pattern can change first-cut positivity while preserving both readings.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.Site`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.claim`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.firstTranspose`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.positiveCut`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.purity`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.result`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.world`
