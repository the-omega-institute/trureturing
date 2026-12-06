# A fresh thermal receiver and two reciprocal pulses

## Abstract

Which split of two reciprocal pulses best preserves entanglement at fixed exchange probability?

**Definition 1.1 (Calibrated rotation).**

Lean statement: `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.Pulse`

*Formalization.* `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.Pulse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The local real target rotation has rows (c,−v) and (v,c), with c²+v²=1. Its flip probability is v². A Hadamard-dressed controlled phase has target eⁱᵅ⁄² exp(−iαX/2). A fixed diagonal change of local axes converts its X rotation into a real rotation. Its conditional scalar is a diagonal phase on the control. On the first pulse it may be moved to the source input and on the second to the receiver output. Thermal preparation and source dephasing commute with the respective diagonal changes. The spectrum of the partially transposed Choi state is invariant under these input and output basis changes.

**Definition 1.2 (Transfer of a source matrix unit).**

Lean statement: `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.receiverUnit`

*Formalization.* `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.receiverUnit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The fresh receiver has excited population b. The first pulse is controlled by the source, then source dephasing multiplies its off-diagonal blocks by s, and the second pulse is controlled by the receiver. The matrix-unit formula sums over the receiver’s two initial populations and the source’s two discarded final values. Complex inputs follow by linear extension. The channel interpretation uses 0≤s≤1, and the algebraic optimum permits any real s.

**Definition 1.3 (Output partial transpose).**

Lean statement: `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.ptChoi`

*Formalization.* `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.ptChoi` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Remigiusz Augusiak; Maciej Demianowicz; Paweł Horodecki (2008). *Universal observable detecting all two-qubit entanglement and determinant-based separability tests*. DOI: [10.1103/PhysRevA.77.030301](https://doi.org/10.1103/PhysRevA.77.030301). URL: <https://doi.org/10.1103/PhysRevA.77.030301>.

*Acknowledgement.* Michał Horodecki; Peter W. Shor; Mary Beth Ruskai (2003). *Entanglement breaking channels*. DOI: [10.1142/S0129055X03001709](https://doi.org/10.1142/S0129055X03001709). URL: <https://doi.org/10.1142/S0129055X03001709>.

*Commentary.*

In input-reference then receiver order the four-by-four real matrix is twice the partially transposed normalized Choi state. Its determinant is sixteen times the normalized determinant. For physical qubit channels, the two-qubit determinant and Choi separability criteria identify a negative determinant with a channel able to retain entanglement. The theorem computes the circuit’s own determinant in this convention.

**Theorem 1.4 (Optimal split and every equality case).**

Lean statement: `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.least_split`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.least_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A,B be the two flip probabilities and u=AB. At fixed u the minimum determinant is [b²−(1−b)²s²u][(1−b)²−b²s²u]. It is attained with A=1 and B=u. For 0≤b≤1, all minimizers are classified by u=0, b=1/2, A=1, or s=0 with b equal to either endpoint. To see the loss for any split, put p=b(1−b). Its excess determinant is u(1−2b)²(1−A)[p+(1−p)s²]. The minimum concerns this determinant witness at fixed exchange probability.

Written interpretation. At two full pulses the four eigenvalues of the normalized partial transpose are [(1−b)±bs]/2 and [b±(1−b)s]/2. In the positive-temperature population range 0≤b≤1/2 and for 0≤s≤1, the smallest is [b−(1−b)s]/2. The channel is entanglement breaking precisely for b≥s/(1+s), including equality. At any fixed u the optimized threshold is b<s√u/(1+s√u) for possible entanglement transfer. These conclusions use the independently established two-qubit separability and channel criteria. A measured gravitational realization further needs independent calibration of the two pulses, dephasing and thermal preparation.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.Pulse`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.least_split`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.ptChoi`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.receiverUnit`
