# Full-support reference calibration

## Abstract

For one fixed selected operation and a full-support spectator, zero summed wrong-sign weight on three probes forces identity transport on the reference.

<a id="describe-reference-factorization-of-zero-wrong-sign"></a>

**Theorem 1.1 (Reference factorization from three zero wrong-sign weights).**

Lean statement: `D5/S3/Quantum/QuantumChannels/ReferenceFullSupport.reference_factorization_of_zero_wrong_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/ReferenceFullSupport.reference_factorization_of_zero_wrong_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Watrous (2018). *The Theory of Quantum Information*. DOI: [10.1017/9781316848142](https://doi.org/10.1017/9781316848142).

*Commentary.*

Fix a finite Kraus family on a spectator space and a complex qubit, with the reference output aligned to the intended transport. The input and output spectator spaces may differ. Prepare the input spectator with one positive-definite matrix, whose trace is one for a physical density. Each reference probe uses the same selected Kraus family.

Use the two computational rays and the plus ray as reference inputs. Pair each unnormalized output with identity on the outgoing spectator and with the corresponding wrong-sign projection on the reference. The theorem assumes the sum of these three trace weights vanishes. It gives a completely positive spectator factor whose tensor product with the reference identity equals the selected matrix map. Trace nonincrease of the selected map implies trace nonincrease of the spectator factor.

Diagonalize the input spectator matrix and expand each trace in its eigenbasis and an output spectator basis. Each weight is a sum of squared wrong-sign amplitudes with strictly positive spectator eigenvalues. The two computational probes force all off-diagonal entries in each qubit block to vanish. The plus probe forces its diagonal entries to agree. Reassemble the scalar blocks and undo the spectator basis change. The matrix-unit basis lifts this Kronecker factorization from individual Kraus matrices to the whole linear map.

In the folded Bell calibration, the four spectator preparations give a uniform mixture. On the plus probe the controlled phase produces a joint wrong-sign weight of 1/8 in the selected Bell label and 361/5200 with the additional AB click. A spectator-only flip can pass the reference probes and change the pair readout. The native model must supply the private preparation, fixed selected operation, and regional readout controls.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/ReferenceFullSupport.reference_factorization_of_zero_wrong_sign`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausChannel](../Foundation/FiniteKrausChannel.md)
- Dependency: [D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity](SparseProbeCoercivity.md)
- Narrative reference: [D5/S3/Quantum/QuantumChannels/ReferenceFullSupport#describe/reference-factorization-of-zero-wrong-sign](ReferenceFullSupport.md#describe-reference-factorization-of-zero-wrong-sign)
