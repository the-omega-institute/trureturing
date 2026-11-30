# A normalized principal core

## Abstract

A normalized principal core

**Theorem 1.1 (normalize_at_positive_diagonal).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.normalize_at_positive_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.normalize_at_positive_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

Simultaneous row and column sign changes make the selected positive diagonal row all ones.

**Theorem 1.2 (normalized_principal_core).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.normalized_principal_core`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.normalized_principal_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

A flat rank-six sign matrix of trace zero can be relabelled and normalized with an invertible principal core containing the first index.

**Theorem 1.3 (positive_diagonal_of_trace_zero).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.positive_diagonal_of_trace_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.positive_diagonal_of_trace_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

A nonempty sign matrix of trace zero has a positive diagonal entry. All negative diagonal entries would give trace equal to the negative order.

**Theorem 1.4 (relabel_schur).**

Lean statement: `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.relabel_schur`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.relabel_schur` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

Permuting the selected core indices and corresponding full columns preserves the Schur reconstruction.

## References

- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.normalize_at_positive_diagonal`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.normalized_principal_core`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.positive_diagonal_of_trace_zero`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Normalization.relabel_schur`
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/PrincipalCore](PrincipalCore.md)
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction](SpectralReduction.md)
