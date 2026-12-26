# Exact incidence reference gain transport

## Abstract

Exact incidence reference gain transport

**Theorem 1.1 (Unit coordinate mass).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.delta_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.delta_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of the coordinate indicator over any finite row set is one.

**Theorem 1.2 (Incidence-edge gain transfer).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.edge_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.edge_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A shared column supports a signed unit transfer between its two actual incident rows with exactly zero column total.

**Theorem 1.3 (Path gain transfer).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.path_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.path_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite directed path in shared-incidence adjacency supports a budget-preserving signed unit transfer between endpoints.

**Theorem 1.4 (Connected incidence transport).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.connected_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.connected_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every zero-total desired row gain is realized by signed changes supported on actual incidences, with zero change to every column budget.

**Theorem 1.5 (Weighted positive seed redistribution).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.weighted_gain_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.weighted_gain_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single seed is redistributed into the prescribed row profile of total one using the actual positive column weights, with exactly conserved column budgets.

**Theorem 1.6 (Strict simultaneous positive row gains).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.strict_weighted_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.strict_weighted_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive seed and positive row profile on a connected graph produce strictly positive gain in every row, without altering column budgets.

**Theorem 1.7 (Explicit finite feasible budget step).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.budget_safe_step`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.budget_safe_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive canonical routes on incidences, every finite supported zero-column-total perturbation admits a positive common step preserving nonnegativity and all column budgets.

**Theorem 1.8 (Local reference coefficient bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.local_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.local_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The within-row reference contrast bounds each weighted overlap coefficient by the square of its source coordinate.

**Theorem 1.9 (Global fidelity bound from local contrasts).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.local_fidelity_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.local_fidelity_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The local coefficient bounds and unit column route totals give a global upper bound of one for the normalized squared-source weighted sum; nonincident contributions are zero.

**Theorem 1.10 (Exact three-column contrast example).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.three_column_contrast`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.three_column_contrast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit algebraic eigenvector of the stated path matrix has the exact adjacent ratios and global ratio, with the larger adjacent ratio between two and three and global ratio greater than three.

**Theorem 1.11 (Exact single cross-route gain factorization).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.cross_gain_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.cross_gain_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero reference dimension, the weighted cross-route gain is exactly the local contrast excess multiplied by the source coordinate divided by reference dimension.

**Theorem 1.12 (Strict gain exactly below local reference threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.cross_gain_positive_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.cross_gain_positive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive source coordinate and reference dimension, the single cross-route gain is strictly positive precisely when the destination coordinate exceeds reference dimension times the source coordinate.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.budget_safe_step`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.connected_transport`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.cross_gain_factor`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.cross_gain_positive_iff`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.delta_sum`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.edge_transport`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.local_coefficient`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.local_fidelity_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.path_transport`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.strict_weighted_gain`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.three_column_contrast`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.weighted_gain_transport`
