# Spherical Coordinate Chambers

## Abstract

Incidence of closed spherical coordinate chambers and their walls.

Let I be a finite index type with decidable equality, E the real Euclidean space with coordinates I, and B the two Boolean signs. The notation B^I denotes functions from I to B. For i in I, write I_i for the other coordinates. The expression extend(i, a, b) assigns b at i and retains a on I_i.

**Definition 1.1 (Oriented coordinate).**

$$\forall (b : B), \forall (x : \mathbb{R}), \operatorname{signed}\left(b, x\right) = \operatorname{if}\left(b, x, -x\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.signed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A positive sign keeps the coordinate and a negative sign reverses it.

**Definition 1.2 (Closed chamber).**

$$\forall (s : B^{I}), \forall (x : E), x \in \operatorname{chamber}\left(s\right) \Leftrightarrow (\operatorname{norm}\left(x\right) = 1 \land (\forall (j : I), 0 \le \operatorname{signed}\left(s_{j}, x_{j}\right)))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.chamber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Intersect the unit sphere with all of the chosen coordinate half-spaces.

**Definition 1.3 (Closed wall).**

$$\forall (i : I), \forall (a : B^{I_{i}}), \forall (x : E), x \in \operatorname{wall}\left(i, a\right) \Leftrightarrow (\operatorname{norm}\left(x\right) = 1 \land \left(x_{i} = 0 \land (\forall (j : I_{i}), 0 \le \operatorname{signed}\left(a_{j}, x_{j}\right))\right))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.wall` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Set coordinate i to zero and impose the chosen signs on the other coordinates.

**Theorem 1.4 (Geometric wall incidence).**

$$\forall (i : I), \forall (a : B^{I_{i}}), \forall (s : B^{I}), \operatorname{Subset}\left(\operatorname{wall}\left(i, a\right), \operatorname{chamber}\left(s\right)\right) \Leftrightarrow (\forall (j : I_{i}), a_{j} = s_{j})$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.wall_sub_chamber_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A unit coordinate vector in the orientation of the wall tests each retained sign. Agreement on those signs suffices because the omitted coordinate vanishes on the wall.

**Theorem 1.5 (The two incident chamber point sets).**

$$\forall (i : I), \forall (a : B^{I_{i}}), (\{C \in \operatorname{Set}\left(E\right) \mid \exists (b : B^{I}), (C = \operatorname{chamber}\left(b\right) \land \operatorname{Subset}\left(\operatorname{wall}\left(i, a\right), C\right))\} = \{\operatorname{chamber}\left(\operatorname{extend}\left(i, a, true\right)\right), \operatorname{chamber}\left(\operatorname{extend}\left(i, a, false\right)\right)\}) \land \left((\operatorname{chamber}\left(\operatorname{extend}\left(i, a, true\right)\right) \ne \operatorname{chamber}\left(\operatorname{extend}\left(i, a, false\right)\right)) \land (\operatorname{Inter}\left(\operatorname{chamber}\left(\operatorname{extend}\left(i, a, true\right)\right), \operatorname{chamber}\left(\operatorname{extend}\left(i, a, false\right)\right)\right) = \operatorname{wall}\left(i, a\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.wall_chambers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A containing chamber has the specified signs away from the omitted coordinate. The omitted coordinate has either sign. A positive unit vector on that axis belongs to just one of the two sets. The two opposite inequalities force this coordinate to vanish in their intersection.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.chamber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.signed`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.wall`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.wall_chambers`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces.wall_sub_chamber_iff`
