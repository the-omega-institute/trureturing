# Projective-plane incidence graphs

## Abstract

Point-line incidence defines a connected graph for every projective plane.

**Definition 1.1 (The incidence graph).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence.incidenceGraph`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence.incidenceGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For point and line types with a membership relation, take their disjoint sum as vertices. A point and a line are adjacent exactly when incident. Each side is independent.

**Theorem 1.2 (Connectivity of the incidence graph).**

$$\forall (P L : Type) [\operatorname{Membership}\left(P, L\right)] [\operatorname{ProjectivePlane}\left(P, L\right)], \operatorname{Connected}\left(\operatorname{incidenceGraph}\left(P, L\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence.incidence_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a point. Joining lines give a walk to every other point. Every line contains a point, using intersection with a fixed line from the plane's defining configuration when necessary.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence.incidenceGraph`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence.incidence_connected`
