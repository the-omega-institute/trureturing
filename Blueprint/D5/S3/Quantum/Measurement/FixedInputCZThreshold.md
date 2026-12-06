# A fixed two-qubit preparation

## Abstract

When do two CZ truth tables certify entanglement of a fixed input?

**Definition 1.1 (Trace-preserving Kraus amplitudes).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.Complete`

*Formalization.* `D5/S3/Quantum/Measurement/FixedInputCZThreshold.Complete` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The stacked Kraus columns are orthonormal. Inputs are written in the XX basis. The output basis is the image of that basis under the ideal CZ.

**Definition 1.2 (One measured success probability).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.success`

*Formalization.* `D5/S3/Quantum/Measurement/FixedInputCZThreshold.success` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The squared modulus of the complete prepared-to-ideal-output matrix element is summed over Kraus outcomes. Each edge ray has squared norm two, so both normalization factors divide the amplitude by two.

**Definition 1.3 (Eight product probes).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.score`

*Formalization.* `D5/S3/Quantum/Measurement/FixedInputCZThreshold.score` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The plus and minus superpositions on each of four square edges are the XZ and ZX preparations. Divide the sum of the eight success probabilities by four to obtain the sum of the two table means.

**Definition 1.4 (Output of the bare input).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.fixedOutput`

*Formalization.* `D5/S3/Quantum/Measurement/FixedInputCZThreshold.fixedOutput` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first column of every Kraus matrix is the response to the fixed input |++>. Summing their outer products gives its density matrix in the physical graph basis.

**Definition 1.5 (Two-qubit separability).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.Separable`

*Formalization.* `D5/S3/Quantum/Measurement/FixedInputCZThreshold.Separable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each term in the convex mixture is a normalized product of computational-basis qubit kets. The productRay transform includes the minus sign of the controlled-Z phase on |11>.

**Theorem 1.6 (Interior calibration).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.calibration_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/FixedInputCZThreshold.calibration_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An intermediate value argument provides positive amplitudes a, c, e satisfying the normalization and stationarity equations.

**Definition 1.7 (Calibrated score).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.threshold`

*Formalization.* `D5/S3/Quantum/Measurement/FixedInputCZThreshold.threshold` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value is one fourth of the sum of the squares of a+c, 1+c and one half plus e. It is approximately 1.8140171629.

**Theorem 1.8 (An all-channel upper bound).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.score_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/FixedInputCZThreshold.score_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expanding the signed probes cancels the cross terms. A weighted two-vector inequality controls each square edge. The weights meet on adjacent Kraus columns and yield a dual bound at fixed-input graph fidelity one half.

**Definition 1.9 (A channel attaining the bound).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.attainer`

*Formalization.* `D5/S3/Quantum/Measurement/FixedInputCZThreshold.attainer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One Kraus operator has diagonal a,c,c,1. Two further operators connect the fixed ray to its adjacent rays, each with forward amplitude one half and return amplitude e.

**Theorem 1.10 (Sharp threshold for the fixed input).**

Lean statement: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.separable_fixed_input_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/FixedInputCZThreshold.separable_fixed_input_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Across all finite Kraus channels yielding a separable |++> output, the score has the stated greatest element. The three-operator channel attains it with an equal mixture of |0+>, |1->, |+0> and |-1>. A strictly larger observed population score forces entanglement of that single output. Sampling uncertainty must be handled when estimating this score.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.Complete`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.Separable`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.attainer`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.calibration_exists`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.fixedOutput`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.score`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.score_le`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.separable_fixed_input_sharp`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.success`
- Truth anchor: `D5/S3/Quantum/Measurement/FixedInputCZThreshold.threshold`
