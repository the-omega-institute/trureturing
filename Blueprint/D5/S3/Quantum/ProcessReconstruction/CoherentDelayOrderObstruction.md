# A two-slot obstruction to coherent order domination

## Abstract

A stationary finite-memory process in which coherent readouts defeat operational domination.

**Theorem 1.1 (Product domination and coherent separation).**

Lean statement: `D5/S3/Quantum/ProcessReconstruction/CoherentDelayOrderObstruction.delay_order_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/ProcessReconstruction/CoherentDelayOrderObstruction.delay_order_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hai Wang (2026). *Quantum Time Series Theory: Stationary Processes, Memory Spectra, and Measurement Records*. DOI: [10.48550/arXiv.2611.23809](https://doi.org/10.48550/arXiv.2611.23809). URL: <https://arxiv.org/abs/2611.23809v3>.

*Commentary.*

Each local operation acts on the exposed memory qubit before the exchange. Two specified measure-and-prepare outcomes replace both original qubits, even when the input is correlated with a history reference. A Pauli Z history prepares the second seam state. Every selected local Kraus word has a product trace effect, and its reachable probability is at most twice the stationary probability. Two local X-basis effects attain this factor. The coherent tester stores the first input and projects the two inputs onto their singlet. Its stationary probability is zero, while its reachable probability is 1/3.

## References

- Truth anchor: `D5/S3/Quantum/ProcessReconstruction/CoherentDelayOrderObstruction.delay_order_separation`
- Dependency: [D5/S3/Resource/CompositeConeProperness](../../Resource/CompositeConeProperness.md)
