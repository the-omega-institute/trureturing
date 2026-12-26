# Ordered directed recovery routes

## Abstract

Ordered directed recovery routes and triangular adversary moments

**Theorem 1.1 (Exact nonnegative triangular moment factors).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_ordered_moment_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_ordered_moment_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite number of ordered coordinates and real reference cost greater than one, the explicit eliminated coefficient recurrence gives positive pivots and nonnegative triangular factors. The literal sum of factor products is the diagonal and forward tied moment matrix. This is the algebraic Gram certificate, without an asserted rank or uniqueness theorem in this native endpoint.

**Theorem 1.2 (Explicit triangular kernel orthogonality).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_canonical_kernel_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_canonical_kernel_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical suffix-difference kernel is explicitly defined by powers of the reference cost. The factor products telescope and every triangular factor annihilates that kernel, without an assumed nullvector.

**Theorem 1.3 (Actual aligned recovery row with rank-one gap).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_ordered_route_row`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_ordered_route_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The directed ordered route has an exact rank-one symmetric quadratic gap at the stated leading threshold, hence passes the literal IncidenceRecoveryCone.rowProbability test when the two probabilities agree. This does not assert the full unequal-probability finite gate.

**Theorem 1.4 (Exact weighted column upper bound from triangular adversaries).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_factorized_ordered_mixed_return`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_factorized_ordered_mixed_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected bilinear return of any competing nonnegative route with the literal equal-type weighted column cap is bounded by the triangular mixture at the leading threshold, with the canonical factor-orthogonal kernel. Both the exact ordered moment factorization and the explicit kernel theorem are consumed here. The written physical theorem supplies integer capacity realization, normalization, uniqueness of the full leading route and moment, and finite-size persistence. This native statement is the aligned scalar certificate, not the full finite all-CPTP uniqueness result.

**Theorem 1.5 (Strict diagonal moment increase along a tied cross return).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.ordered_one_arc_moment_growth`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.ordered_one_arc_moment_growth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite moment-vector own/cross tie enforces the lower bound of the squared reference cost times the source diagonal on the destination diagonal, hence strict increase when the source diagonal is positive and reference cost exceeds one. This excludes directed cycles on the positive-moment stratum of actual optimal return graphs under the written complementary-slackness reduction.

**Theorem 1.6 (Strictly stronger two-step ordered moment spread).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.ordered_two_step_moment_spread`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.ordered_two_step_moment_spread` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three actual finite moment vectors with both successive return ties and the nonadjacent return cap, projecting off the middle vector and applying squared Cauchy-Schwarz forces the exact product bound on successive diagonal excesses. This is the native moment inequality used by the written route DAG path-spread theorem.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_canonical_kernel_orthogonal`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_factorized_ordered_mixed_return`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_ordered_moment_factorization`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_ordered_route_row`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.ordered_one_arc_moment_growth`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.ordered_two_step_moment_spread`
- Dependency: [D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk](SymmetricRowRisk.md)
