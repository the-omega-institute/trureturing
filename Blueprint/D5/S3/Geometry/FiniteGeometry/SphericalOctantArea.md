# Spherical Octant Area

## Abstract

Surface area of the closed positive octant in the unit two-sphere.

Write S for the unit sphere in the Euclidean space of three real coordinates. Surface is the measure on S induced from Euclidean volume by Measure.toSphere. The subscript of a point denotes its real coordinate.

**Definition 1.1 (The closed positive octant).**

$$\forall (x : S), x \in \operatorname{positiveOctant} \Leftrightarrow (\forall (i : \operatorname{Fin}\left(3\right)), 0 \le x_{i})$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/SphericalOctantArea.positiveOctant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive octant contains the unit points whose three coordinates are all nonnegative.

**Theorem 1.2 (Area of the octant).**

$$\operatorname{Surface}\left(\operatorname{positiveOctant}\right) = \operatorname{ofReal}\left(\frac{\pi}{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalOctantArea.positiveOctant_area` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Changing coordinate signs preserves Euclidean volume. The eight open octants partition the open unit ball off its null coordinate planes. Removing these planes preserves the radial cone volume. The sphere measure multiplies the cone volume by three.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalOctantArea.positiveOctant`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalOctantArea.positiveOctant_area`
