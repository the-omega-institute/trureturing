# Marginal correlation at vanishing replica gap

## Abstract

Approximate saturation of tripartite replica coarse graining.

**Theorem 1.1 (Uniform moment floors and divergent mutual information).**

Lean statement: `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation.stable_moments_and_vanishing_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation.stable_moments_and_vanishing_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. Gadde, S. Jain, V. Krishna, H. Kulkarni, and T. Sharma (2024). *Monotonicity conjecture for multi-party entanglement. Part I*. DOI: [10.1007/JHEP02(2024)025](https://doi.org/10.1007/JHEP02(2024)025). URL: <https://arxiv.org/abs/2308.16247v1>.

*Commentary.*

Fix an integer replica order n at least two and a probability a strictly between zero and one. A weighted GHZ family places mass a on the first label and distributes the remainder equally over a growing set. Its three-party replica moment is at least a to the power n squared, and its merged moment is at least a to the power n. The nonnegative entropy gap tends to zero. The trace norm from the merged marginal to the product of its marginals tends to 2(1 − a²), and the quantum mutual information of that marginal diverges.

**Theorem 1.2 (Failure of a dimension-independent trace-norm bound).**

Lean statement: `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation.no_dimension_independent_modulus`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation.no_dimension_independent_modulus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. Gadde, S. Jain, V. Krishna, H. Kulkarni, and T. Sharma (2024). *Monotonicity conjecture for multi-party entanglement. Part I*. DOI: [10.1007/JHEP02(2024)025](https://doi.org/10.1007/JHEP02(2024)025). URL: <https://arxiv.org/abs/2308.16247v1>.

*Commentary.*

Even with these positive moment floors, every dimension-independent modulus that tends to zero fails to bound the trace norm from the merged marginal to the product of its marginals in terms of the Rényi entropy gap.

## References

- Truth anchor: `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation.no_dimension_independent_modulus`
- Truth anchor: `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation.stable_moments_and_vanishing_gap`
- Dependency: [D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaCoarseGraining](TripartiteReplicaCoarseGraining.md)
