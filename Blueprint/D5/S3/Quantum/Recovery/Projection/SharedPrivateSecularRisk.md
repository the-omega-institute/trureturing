# Exact heterogeneous shared-private incidence minimax

## Abstract

Exact secular optimal recovery for heterogeneous shared-private rows

**Theorem 1.1 (Actual arbitrary-route secular lower certificate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SharedPrivateSecularRisk.actual_secular_all_routes_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SharedPrivateSecularRisk.actual_secular_all_routes_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each actual private singleton test requires its own route mass, leaving an explicit upper budget for the shared row. For any positive normalized weights solving the secular relations, uniform q and the normalized squared weights p certify the secular value as a lower bound on every compatible full referenceTests decoder, without a symmetry, twin, or rank-one restriction.

**Theorem 1.2 (Sharp actual full optimum with an explicit asymmetric route).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SharedPrivateSecularRisk.actual_shared_private_secular_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SharedPrivateSecularRisk.actual_shared_private_secular_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual finite incidence contains one shared unit row and any finite family of private singleton rows. At a positive secular weight solution with the displayed ratio bound, the shared coefficient matrix is the rank-one ratio minus the constant risk, and each private row receives own mass 1−t. All source budgets and full physical referenceTests hold exactly; the preceding all-routes lower certificate proves optimality. Secular root existence for integer degree spread at most the number of shared labels, the active-subset extensions, the quantitative strict symmetry gap and the operator-level all-CPTP attachment are separate written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SharedPrivateSecularRisk.actual_secular_all_routes_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SharedPrivateSecularRisk.actual_shared_private_secular_optimum`
- Dependency: [D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk](DoublyStochasticDirectedRisk.md)
