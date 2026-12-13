# Reconstructing the full repetition syndrome from one parity

## Abstract

A stochastic reconstruction of the full syndrome from its measured parity has an exact angle criterion.

**Theorem 1.1 (Exact stochastic reconstruction at even length).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction.reconstruct_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction.reconstruct_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Commentary.*

Subtract the laws of the two logical X eigenstates. When their signed contrast is nonzero, the difference forces both stochastic rows to be uniform on their own parity classes. Averaging the laws then makes the baseline constant within each class. Flipping two physical signs preserves the class and can reverse any prescribed two-site sign product. Its expectation therefore vanishes, and independence identifies the expectation with the product of the corresponding cosines. A single nonzero cosine cancels between complementary words. When interference vanishes, both rows can return the common law.

**Theorem 1.2 (The two-site syndrome).**

Lean statement: `D5/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction.reconstruct_length_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction.reconstruct_length_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric Huang, Andrew C. Doherty, Steven Flammia (2019). *Performance of quantum error correction with coherent errors*. DOI: [10.1103/PhysRevA.99.022313](https://doi.org/10.1103/PhysRevA.99.022313). URL: <https://arxiv.org/abs/1805.08227v2>.

*Commentary.*

The only adjacent check equals the parity readout. Its two classes are singletons, so the kernel returning the unique syndrome in the observed class works at every angle.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction.reconstruct_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Repetition/SyndromeParityReconstruction.reconstruct_length_two`
- Dependency: [D5/S3/Estimation/DecisionRisk/DescentDefectBounds](../../../Estimation/DecisionRisk/DescentDefectBounds.md)
- Dependency: [D5/S3/Quantum/Recovery/Repetition/SyndromeContrast](SyndromeContrast.md)
