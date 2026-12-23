# The joint threshold from retained failures

## Abstract

Finite conclusive effects with retained herald flags.

**Theorem 1.1 (Failure overlap sets the exact conclusive threshold).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/WalshRetainedFailureCapacity.retained_failure_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/WalshRetainedFailureCapacity.retained_failure_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Terry Rudolph, Robert W. Spekkens and Peter S. Turner (2003). *Unambiguous discrimination of mixed states*. DOI: [10.1103/PhysRevA.68.010301](https://doi.org/10.1103/PhysRevA.68.010301). URL: <https://arxiv.org/abs/quant-ph/0303071v2>.

*Commentary.*

For each number of failures, the true state has a normalized successful-clock block and the comparison state has a positive definite successful-clock block. The failure registers consist of repeated copies of normalized pure amplitudes. A conclusive effect can depend on the flag count and must have zero expectation under the comparison input. The theorem gives an equivalence between realizing an exact nonnegative conclusive weight and that weight being at most the closed binomial capacity.

The zero-pairing constraint restricts the conclusive effect to the kernel of the comparison state, as in the support argument of Rudolph, Spekkens and Turner. The kernel projector attains the largest effect. A common positive rescaling realizes each smaller weight, and the zero effect realizes zero. In every sector the positive definite successful block leaves the support identified by the pure failure ray. The squared overlap of its repeated amplitudes is a power of the one-clock squared overlap. The binomial sum gives the capacity for the supplied herald probabilities.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/WalshRetainedFailureCapacity.retained_failure_threshold`
- Dependency: [D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail](../../Divergence/ConditionalPencil/PetzFilledPencilTail.md)
- Dependency: [D5/S3/Quantum/Measurements/FiniteMemoryHistoryCapacity](../../Measurements/FiniteMemoryHistoryCapacity.md)
- Dependency: [D5/S3/Quantum/PureState/PureStateHandshake](../../PureState/PureStateHandshake.md)
- Dependency: [D5/S3/Quantum/PureState/QuantumMemoryBudget](../../PureState/QuantumMemoryBudget.md)
