# The Coordinate Sightline Projection

## Abstract

Coordinate projection weights and visible orientations for a sightline.

Let I be a finite index type with decidable equality, and let K be a field. Directions and axes are coordinate vectors in K indexed by I. The weight and visibility theorems use a linear order on K compatible with the field operations. The visibility count does not need finiteness of I.

**Definition 1.1 (Squared coordinate sum).**

$$\forall (v : K^{I}), \operatorname{squareSum}\left(v\right) = \sum_{j \in I} \left(v_{j}\right)^{2}$$

*Formalization.* `D5/S3/Geometry/ProjectionRange/SightProjection.squareSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Square each coordinate and sum over the coordinate set.

**Definition 1.2 (Coordinate axis).**

$$\forall (i : I), \forall (j : I), \operatorname{basisAxis}\left(i\right)_{j} = \operatorname{if}\left((j = i)\right) \operatorname{then}\left(1\right) \operatorname{else}\left(0\right)$$

*Formalization.* `D5/S3/Geometry/ProjectionRange/SightProjection.basisAxis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The standard basis vector has coordinate one at its own index and zero elsewhere.

**Definition 1.3 (The screen component of an axis).**

$$\forall (v : K^{I}), \forall (i : I), \forall (j : I), \operatorname{screenAxis}\left(v, i\right)_{j} = \operatorname{basisAxis}\left(i\right)_{j} - \frac{v_{i}}{\operatorname{squareSum}\left(v\right)} \times v_{j}$$

*Formalization.* `D5/S3/Geometry/ProjectionRange/SightProjection.screenAxis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the component parallel to the sightline. For a zero denominator, Lean's division returns zero. The projection law uses a nonzero sightline.

**Theorem 1.4 (A sightline along an axis).**

$$\forall (k : I), \forall (i : I), \operatorname{screenAxis}\left(\operatorname{basisAxis}\left(k\right), i\right) = \operatorname{if}\left((i = k)\right) \operatorname{then}\left(0\right) \operatorname{else}\left(\operatorname{basisAxis}\left(i\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProjectionRange/SightProjection.principal_axis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected coordinate vanishes from the screen. Every other basis vector is unchanged.

**Theorem 1.5 (Orthogonality, total weights and axis collapse).**

$$\forall (v : K^{I}), \neg(v = 0) \Rightarrow ((\forall (i : I), \operatorname{squareSum}\left(\operatorname{screenAxis}\left(v, i\right)\right) = 1 - \frac{\left(v_{i}\right)^{2}}{\operatorname{squareSum}\left(v\right)} \land \sum_{j \in I} \operatorname{screenAxis}\left(v, i\right)_{j} \times v_{j} = 0) \land \left(\sum_{i \in I} \frac{\left(v_{i}\right)^{2}}{\operatorname{squareSum}\left(v\right)} = 1 \land \left(\sum_{i \in I} \operatorname{squareSum}\left(\operatorname{screenAxis}\left(v, i\right)\right) = \operatorname{card}\left(I\right) - 1 \land \left(\neg(\forall (i : I), \operatorname{squareSum}\left(\operatorname{screenAxis}\left(v, i\right)\right) = 1) \land (\forall (i : I), \operatorname{screenAxis}\left(v, i\right) = 0 \Leftrightarrow (\exists (a : K), \neg(a = 0) \land v = a \cdot \operatorname{basisAxis}\left(i\right)))\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProjectionRange/SightProjection.projection_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero direction has a positive squared coordinate sum. Expand the square of the screen vector and combine its cross term with the axial square. The same coordinate sum makes the screen orthogonal to the direction. The axial weights add to one, so the transverse weights add to the number of axes minus one and cannot all equal one. An axis collapses exactly when the sightline is a nonzero scalar multiple of that axis.

**Definition 1.6 (Visibility of a signed coordinate axis).**

$$\forall (v : K^{I}), \forall (a : I \times Bool), \operatorname{visible}\left(v, a\right) \Leftrightarrow 0 < \operatorname{if}\left((a_{2} = true)\right) \operatorname{then}\left(v_{a_{1}}\right) \operatorname{else}\left(-v_{a_{1}}\right)$$

*Formalization.* `D5/S3/Geometry/ProjectionRange/SightProjection.visible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

True selects the positive orientation. The open half-space tests a strict inequality.

**Theorem 1.7 (Visible orientations count the nonzero coordinates).**

$$\forall (v : K^{I}), \operatorname{card}\left(\{a : I \times Bool \mid \operatorname{visible}\left(v, a\right)\}\right) = \operatorname{card}\left(\{i : I \mid \neg(v_{i} = 0)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProjectionRange/SightProjection.visible_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Forget the sign of a visible axis. At every nonzero coordinate there is exactly one sign with a positive signed value, and a zero coordinate contributes neither sign. Here card is the natural cardinality, which returns zero on infinite types.

## References

- Truth anchor: `D5/S3/Geometry/ProjectionRange/SightProjection.basisAxis`
- Truth anchor: `D5/S3/Geometry/ProjectionRange/SightProjection.principal_axis`
- Truth anchor: `D5/S3/Geometry/ProjectionRange/SightProjection.projection_laws`
- Truth anchor: `D5/S3/Geometry/ProjectionRange/SightProjection.screenAxis`
- Truth anchor: `D5/S3/Geometry/ProjectionRange/SightProjection.squareSum`
- Truth anchor: `D5/S3/Geometry/ProjectionRange/SightProjection.visible`
- Truth anchor: `D5/S3/Geometry/ProjectionRange/SightProjection.visible_count`
