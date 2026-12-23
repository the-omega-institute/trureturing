# Weighted ratio cycles in the nine-cube

## Abstract

Weighted vacant Huang rows impose exact coordinate-word constraints on permutation cycles.

**Theorem 1.1 (Cancellation around a permutation).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.permuted_ratio_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.permuted_ratio_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the amplitude equations indexed by a finite set cancels the nonzero amplitudes because the successor is a permutation. The products of the two weight lists must agree.

**Theorem 1.2 (Coordinate counts from universal products).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.universal_product_coordinate_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.universal_product_coordinate_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two coordinate-weight products are equal for every positive weighting, evaluating a weighting that differs from one on a single coordinate identifies its multiplicity.

**Theorem 1.3 (Exact weighted vacant-row ratio).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.two_contact_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.two_contact_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A signed Huang row with only two possibly nonzero contacts has zero sum exactly in the direction needed here. The flip coefficients have absolute value one, so weighted absolute amplitudes agree.

**Theorem 1.4 (Weight product around vacant rows).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.weighted_absent_cycle_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.weighted_absent_cycle_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the two-contact cancellation at each gap and multiply the resulting amplitude equations around the given permutation. All occupied amplitudes are nonzero.

**Theorem 1.5 (Universal coordinate multiplicity obstruction).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.universal_absent_cycle_coordinate_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.universal_absent_cycle_coordinate_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every positive weighting admits the prescribed nonzero amplitudes and vacant-row equalities, the two coordinate words must have the same multiplicity of each axis. This condition can reject a candidate using only the vacant rows and their occupied contacts, before solving the remaining eigenvector equations.

In the centered order-90 reduction of Hong–Wu–Xia Problem 2, a connected signed cubic candidate with fifteen edges in each direction has a four-step vacant-row cycle with unequal coordinate words. The theorem gives the reusable weighted obstruction used to eliminate that candidate. The finite support classification and verification of its particular contacts are separate steps.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.permuted_ratio_product`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.two_contact_ratio`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.universal_absent_cycle_coordinate_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.universal_product_coordinate_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9WeightedRatioCycle.weighted_absent_cycle_product`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9IsotropicHuang](../Q9IsotropicHuang.md)
