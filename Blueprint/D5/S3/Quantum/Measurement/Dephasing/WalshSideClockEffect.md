# Exact spin balance with a single side measurement

## Abstract

Positive-definiteness threshold for a single side-register measurement.

**Theorem 1.1 (A scaled clock difference determines feasibility).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/WalshSideClockEffect.accepting_effects_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/WalshSideClockEffect.accepting_effects_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be positive semidefinite and let a self-adjoint unitary U exchange it with B = UAU. Assume A+B is positive definite. The ratio L is at least one. In the Walsh readout L is the matching-spin mass divided by the opposite-spin mass. The goal is to accept either measured spin using two outcomes of one side POVM. Both matching-spin acceptance probabilities must be positive. The opposite outcome for each input state has acceptance probability L times as large, so their successful spin masses agree.

The two effects and their residual form such a measurement exactly when LA−B fails to be positive definite. Positive definiteness would make the trace pairing with each nonzero positive effect strictly positive. Summing the two pairings after exchanging the second effect gives zero by the balance laws. Conversely, a nonpositive quadratic direction for LA−B can be combined with the identity, whose pairing is (L−1) tr(A), to make a nonzero positive effect of zero pairing. When the trace pairing with the identity vanishes, take the identity directly. Scale the chosen effect and its conjugate to at most half the identity. Positive definiteness of A+B and the balance then guarantee strictly positive success. The equality case includes positive semidefinite singular differences.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/WalshSideClockEffect.accepting_effects_iff`
- Dependency: [D5/S3/Quantum/Measurements/FiniteMemoryHistoryCapacity](../../Measurements/FiniteMemoryHistoryCapacity.md)
