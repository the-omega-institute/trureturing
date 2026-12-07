# Exact antipodal preparation from identical cube rays

## Abstract

Exact antipodal preparation from identical cube rays.

The promised qubit is one of the eight cube rays. In the chosen coordinates its spinor is proportional to (1,z), where the squared modulus u satisfies 1+u²=4u and z⁴=u². The input space is the full N-qubit tensor space. The squared norm of the repeated spinor is (1+u)ⁿ.

**Theorem 1.1 (Normalizing the full tensor input).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.tensor_spinor_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeOptimality.tensor_spinor_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every number of copies and every promised input, the trace of the repeated spinor projector is (1+u)ⁿ. The computational basis partitions by Hamming weight, which gives exactly the binomial sum.

**Theorem 1.2 (Zero success through three copies).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.at_most_three_tensor_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeOptimality.at_most_three_tensor_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A completely positive map that annihilates the original qubit direction on every promised input vanishes on each of those input projectors. Compress each Kraus operator to the Dicke sector. The two latitudes and four azimuths force every coefficient in its two row polynomials to vanish.

**Theorem 1.3 (The pointwise four-copy upper bound).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.four_tensor_cp_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeOptimality.four_tensor_cp_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose a trace-nonincreasing completely positive success map sends each of the eight normalized four-copy inputs to a nonnegative multiple of its exact antipodal projector. Its success probability on each input is at most two thirds. The overlap constraints restrict each compressed Kraus operator to the same three-dimensional input support, whose probability on each promised ray is two thirds.

**Theorem 1.4 (Two thirds are attained on every ray).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.four_tensor_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeOptimality.four_tensor_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One completely positive trace-nonincreasing map takes every normalized four-copy input to two thirds of the normalized antipodal projector on the full input space.

**Theorem 1.5 (A deterministic channel for every larger input).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.at_least_five_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeOptimality.at_least_five_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every N at least five, one completely positive trace-preserving channel sends each normalized input to its normalized antipodal projector. Five copies use the Dicke-sector channel and a fixed output outside that sector. The other copies can be traced out before the channel.

## References

- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.at_least_five_exact`
- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.at_most_three_tensor_zero`
- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.four_tensor_attains`
- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.four_tensor_cp_upper`
- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeOptimality.tensor_spinor_trace`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/PureState/CubeAntipodeInstruments](CubeAntipodeInstruments.md)
