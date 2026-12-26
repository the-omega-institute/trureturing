# Exact decoder-free heterogeneous shared-row feasibility

## Abstract

Finite adversary dual of shared-private incidence

**Theorem 1.1 (Equivalent expanded actual column-budget dual inequality).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.dualTest_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.dualTest_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The decoder-free affine moment inequality is equivalent to fidelity bounded above by the risk, diagonal reserve contribution, and the actual residual column budgets times their moment column maxima. This exact identity is directly consumed by the infinite single-versus-mixed adversary counterfamily.

**Theorem 1.2 (Complete convex-moment dual of actual residual row feasibility).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_residual_route_iff_convex_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_residual_route_iff_convex_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual nonnegative residual source columns with the private singleton budget satisfy every full protected probability row test if and only if every convex adversarial moment satisfies the decoder-free scalar inequality. Compactness of the physical residual columns and pinned finite-subfamily Sion separation give the converse; the column maximum is attained by an explicit one-destination residual allocation. The primal is finite-dimensional semi-infinite linear feasibility, not a row discretization.

**Theorem 1.3 (Exact affine moment compression to at most m²+1 actual probability pairs).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_finite_adversary_compression`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_finite_adversary_compression` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every convex moment of the actual fidelity and source-destination probability products admits a nonnegative normalized finite witness. The total matrix mass is one, so rank-nullity for its linear mass functional reduces the affine Carathéodory support bound to m²+1, including zero weights and arbitrary distinct row tests.

**Theorem 1.4 (Exact finite dual characterization including necessary singleton budgets).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_shared_cone_iff_finite_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_shared_cone_iff_finite_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative success, the full actual shared matrix cone after private singleton allocation, with no symmetry or support restriction and all protected rowProbability tests, is feasible exactly when every singleton residual budget is nonnegative and all bounded-size adversarial mixtures satisfy the explicit dual inequality. The proof constructs the diagonal reserve and converts arbitrary compatible shared matrices in both directions. The separate variational optimum formula and the operator-level all-CPTP group/channel reduction remain written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_finite_adversary_compression`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_residual_route_iff_convex_dual`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_shared_cone_iff_finite_dual`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.dualTest_iff`
- Dependency: [D5/S3/Quantum/Recovery/Projection/ReferenceRiskGrowth](ReferenceRiskGrowth.md)
