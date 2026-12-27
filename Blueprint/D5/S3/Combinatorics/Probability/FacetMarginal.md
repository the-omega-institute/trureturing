# Actual separate flat face observations and signed integral recovery

## Abstract

Signed face marginals and complete tripartite fibres

**Theorem 1.1 (Actual three-channel equivalence is unique signed contrast coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/FacetMarginal.actual_tripartite_observations_eq_iff_contrast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/FacetMarginal.actual_tripartite_observations_eq_iff_contrast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Encode each pair label as a singleton; meeting different labels yields the empty set. The protected controlled-meet theorem identifies the actual full positive-horizon observation with the pushforward. On a complete tripartite grid, literal pair-label fibre sums are the three coordinate marginals. Equality of all three separate observations for two nonnegative hidden weights is equivalent to their signed difference being the contrast extension of one unique off-anchor array. This consumes the exact kernel parametrization, not merely dimensional rank or abstract channel equality.

**Theorem 1.2 (Complete-grid pair marginals admit a signed joint exactly when their overlaps agree).**

Lean statement: `D5/S3/Combinatorics/Probability/FacetMarginal.exists_joint_iff_pairwise_consistent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/FacetMarginal.exists_joint_iff_pairwise_consistent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix one anchor in each finite alphabet. Three prescribed pair arrays have a joint over any additive commutative group precisely when the three common one-coordinate marginals agree. An explicit seven-term anchored inclusion-exclusion lift supplies the joint using only addition and subtraction; in particular the integer image has no divisibility obstruction. This is a signed consistency theorem; it does not assert a nonnegative coupling or marginal-polytope feasibility.

**Theorem 1.3 (The complete-grid zero-marginal kernel has free off-anchor coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/FacetMarginal.existsUnique_zero_pair_marginals`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/FacetMarginal.existsUnique_zero_pair_marginals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every off-anchor box array over any additive commutative group extends uniquely to a complete tripartite array with all three pair marginals zero. The extension fills each anchor coordinate by the negative sum of its other coordinates, in each axis. This gives integral coordinates for the full signed kernel independent of divisions or real rank. The full arbitrary-coordinate-face menu theorem, sparse support threshold and topological torsion are separate written results, not claimed by this declaration.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/FacetMarginal.actual_tripartite_observations_eq_iff_contrast`
- Truth anchor: `D5/S3/Combinatorics/Probability/FacetMarginal.existsUnique_zero_pair_marginals`
- Truth anchor: `D5/S3/Combinatorics/Probability/FacetMarginal.exists_joint_iff_pairwise_consistent`
- Dependency: [D5/S3/Combinatorics/Probability/ControlledMeetObservation](ControlledMeetObservation.md)
