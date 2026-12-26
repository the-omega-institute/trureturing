# Exact source-budget preserving cycle redirection

## Abstract

Actual recovery permutation cycle refunds

**Theorem 1.1 (Permutation cycle source budget conservation and crossing deletion).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_budget_and_delete`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_budget_and_delete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal destination-weighted own and crossing column costs are conserved exactly by redirecting a common scaled crossing mass to the originating own route. All coefficients stay nonnegative and a crossing on which the removed mass is attained becomes zero; all unrelated crossing entries are unchanged. Fixed points of the permutation are not charged.

**Theorem 1.2 (Full probability gate preserved by a bounded-interval cycle refund).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_row_gate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_row_gate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The redirected matrix satisfies the full actual IncidenceRecoveryCone.rowProbability for arbitrary p and q under the explicit quadratic interval cap on the loss and coefficients. The proof evaluates the original gate at the new reciprocal partner, establishes the weighted cyclic Kantorovich bound by a scaled square and permutation invariance, consumes the existing denominator identity and reciprocal weighted Cauchy supplier, and does not assert arbitrary pairwise return monotonicity.

**Theorem 1.3 (All-size coefficient regime for integer reference cost at least two).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_physical_row_gate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_physical_row_gate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For loss at least one half, scaled coefficient bound at most one, and reference cost at least two, the exact interval cap follows without a small-size asymptotic assumption. This gives an actual all-probability cycle-refund theorem in that coefficient regime. The attachment to literal homogeneous integer physical profiles and iteration to a complete acyclic optimizer, together with the optimal mixed-adversary positive-stratum theorem, remain written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_budget_and_delete`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_physical_row_gate`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_row_gate`
- Dependency: [D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk](DoublyStochasticDirectedRisk.md)
