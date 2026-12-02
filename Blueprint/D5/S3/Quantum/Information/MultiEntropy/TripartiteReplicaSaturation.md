# Saturation of tripartite replica coarse graining

## Abstract

Equality in finite tripartite replica coarse graining.

**Theorem 1.1 (Saturation characterizes product marginals).**

Lean statement: `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaSaturation.E_saturation_iff_all_mergers`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaSaturation.E_saturation_iff_all_mergers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. Gadde, S. Jain, V. Krishna, H. Kulkarni, and T. Sharma (2024). *Monotonicity conjecture for multi-party entanglement. Part I*. DOI: [10.1007/JHEP02(2024)025](https://doi.org/10.1007/JHEP02(2024)025). URL: <https://arxiv.org/abs/2308.16247v1>.

*Commentary.*

For a normalized pure state on three finite parties and every integer replica order at least two, each pair merger saturates the original moment inequality exactly when the reduced state on that pair is the product of its two marginals. The absolute-moment bound has the same equality criterion. In a Schur basis the trace equality forces every off-diagonal entry to vanish. The resulting normality forces the positive Gram matrix to commute with the replica cycle. That cycle permutes only one party's replica labels, which forces the two-party marginal to factor. The proof also covers singular marginals.

## References

- Truth anchor: `D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaSaturation.E_saturation_iff_all_mergers`
- Dependency: [D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaCoarseGraining](TripartiteReplicaCoarseGraining.md)
