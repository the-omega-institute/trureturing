# Midpoint directions at a twin three-partner contact

## Abstract

The two midpoint rows of a twin three-partner contact select a common direction.

**Theorem 1.1 (Both midpoints choose the same high axis).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9TwinThreePartnerContact.exterior_midpoints_choose_same_high_axis`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9TwinThreePartnerContact.exterior_midpoints_choose_same_high_axis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume two separated induced cubic supports in the nine-cube are balanced for the Huang signing. Take a realized distance-two contact at a fixed parity on axes a and b. At that parity the partners of a lie among b, p, and q, and the partners of b lie among a, p, and q.

Each midpoint row on the opposite shore contains the known contact direction and one of p and q. Different choices force two opposite exterior corners of a coordinate square to have precisely the other two corners as neighbors. The negative Huang square forbids these two cancellations, so the choices agree.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9TwinThreePartnerContact.exterior_midpoints_choose_same_high_axis`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9CoherentExteriorFragment](../Q9CoherentExteriorFragment.md)
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9DegreeThreeContactOrbit](../Q9DegreeThreeContactOrbit.md)
