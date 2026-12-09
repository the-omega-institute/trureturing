# Absolute mass at a signed cut

## Abstract

Coherent signed rows control absolute mass and force repeated incidences.

**Theorem 1.1 (Coherent signed rows give a mass identity).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass.signed_cut_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass.signed_cut_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On an occupied row, a coherent lower contribution of magnitude at most the eigenvalue leaves an upper contribution with the same phase. Their magnitudes add to the eigenvalue. On unoccupied rows the two contributions cancel and have equal magnitude. Summing both cases gives the exact mass identity.

**Theorem 1.2 (A capacity bound forces repeated incidences).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass.collision_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass.collision_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A bound on the upper absolute mass bounds the lower absolute mass through the identity. Subtracting absolute mass from squared mass counts each lower row of magnitude r with weight r(r − 1). This counts ordered pairs in the net magnitude, so rows of magnitude zero or one contribute zero.

In the centered 33-edge case at order 90, write a for the number of lower triangles. When the lower wedge contribution has squared mass 99 and occupied-row mass 33, the upper contraction capacity is six times the number 34 − a of occupied six-sets. With 45 − a occupied five-rows the bound becomes 3a − 36.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass.collision_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass.signed_cut_mass`
