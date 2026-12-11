# Quantum readout of the marked Walsh rank cap

## Abstract

Quantum readout of the marked Walsh rank cap

**Theorem 1.1 (The weighted parity rank bounds the gap between optimal marked and erased readouts).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.physical_marked_rank_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.physical_marked_rank_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conditioned parity and independent marginalization define different finite experiments in one diagonal density-state model. Every complex effect is bounded and both extrema are attained by diagonal projectors. The exact bias difference is the original weighted Walsh parity response plus the deletion tent, divided by the number of mark flags and the common intensity scale.

**Theorem 1.2 (Forgetting is the actual partial trace).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.forgotten_is_actual_marginal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.forgotten_is_actual_marginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The forgotten state equals the literal sum of diagonal blocks over the independent sign, including the off-diagonal zero identities.

**Theorem 1.3 (Selected, independent, and forgotten experiments are density matrices).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.all_experiments_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.all_experiments_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single input-only intensity bound suffices for positive semidefiniteness and unit trace of both binary labels in all three experiments.

**Theorem 1.4 (Bias equals twice the actual success probability minus one).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.equal_prior_success`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.equal_prior_success` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two outcome effects are E and I minus E, and the success formula is the trace rule for two equally likely labels.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.all_experiments_density`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.equal_prior_success`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.forgotten_is_actual_marginal`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.physical_marked_rank_cap`
- Dependency: [D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity](../../../Combinatorics/SubspaceCodes/WeightedCircuitParity.md)
