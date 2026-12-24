# Exact signed transport for binary reliability experiments

## Abstract

Exact signed transport for binary reliability experiments

**Theorem 1.1 (Coarse transport with column reliability budgets is equivalent to signed transport).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.budget_iff_signed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.budget_iff_signed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each target column uses one bias factor, its requested first moment divided by its available first moment. The zero-budget column is handled by a fair sign split. The reverse implication forgets the sign and uses nonnegative source reliability.

**Theorem 1.2 (Every feasible coarse transport dominates all target hinge tests).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.stop_loss_of_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.stop_loss_of_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonnegative hinge dominates both zero and the centered reliability. Sum first down each target column, then over columns; the source marginal recovers its hinge expectation. This proves necessity, not the finite dual converse.

**Theorem 1.3 (A reliability budget certifies one stochastic channel for both binary labels).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.budget_iff_common_channel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.budget_iff_common_channel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize the same-sign and flipped masses by the strictly positive source mass. The two target signs and both source labels are transported by the resulting single equivariant kernel. Conversely its action recovers the signed joint masses. For the probability-law interpretation, the source and target masses each sum to one and all reliabilities lie in [0,1].

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.budget_iff_common_channel`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.budget_iff_signed`
- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/SignedReliability.stop_loss_of_budget`
