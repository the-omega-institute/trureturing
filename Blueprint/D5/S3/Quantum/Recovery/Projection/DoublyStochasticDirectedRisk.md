# Exact asymmetric fixed-route incidence recovery

## Abstract

Exact quantum recovery risk for doubly stochastic directed routes

**Theorem 1.1 (Sharp full probability cone of a doubly stochastic directed shared row).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_shared_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_shared_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected rowProbability tests for B=(I+S)/4 and arbitrary nonnegative doubly stochastic S hold exactly at and above 1−1/(2m), with no constraint on test support or S symmetry. The proof uses contraction of the centered second moment and a pointwise reciprocal identity, followed by weighted Cauchy on the full two-test probability cone. Uniform test weights are the exact lower witness.

**Theorem 1.2 (Actual compatible shared-plus-private integer incidence route).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_incidence_risk`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_incidence_risk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal physical unit-multiplicity incidence has one shared row on all labels and one private singleton per label. Its prescribed nonnegative directed shared route and half-mass private own route have exact unit source budgets, and the full protected processed-dimension-one referenceTests threshold is sharp. The written all-CPTP reduction attaches this to fixed-decoder trace-distance risk. This does not optimize over alternate decoder routes.

**Theorem 1.3 (Geometric symmetric relaxation strictly fails on every nonsymmetric directed kernel).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_geometric_relaxation_failure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_geometric_relaxation_failure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every nonsymmetric doubly stochastic S, the preceding actual compatible referenceTests hold at the sharp risk, yet the symmetric pair-geometric copositive relaxation fails on a uniform test. The strict loss follows from pairwise arithmetic-geometric mean and the exact total shared coefficient mass. This separates genuinely directed higher-label recovery cones from the simpler symmetric geometric gate. Full bipartite strongly connected component classification of equality and the complete physical channel assembly remain written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_geometric_relaxation_failure`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_incidence_risk`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/DoublyStochasticDirectedRisk.actual_directed_shared_threshold`
- Dependency: [D5/S3/Quantum/Recovery/Projection/ReferenceRiskGrowth](ReferenceRiskGrowth.md)
