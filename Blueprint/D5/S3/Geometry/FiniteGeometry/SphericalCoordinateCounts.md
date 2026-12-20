# The Three Coordinate Great Circles

## Abstract

Chambers, walls and poles for the three coordinate great circles.

I is the three-element coordinate index type, E is its real Euclidean space, and B is the Boolean sign type. Chambers are the closed spherical point sets indexed by all assignments of signs to the three axes. Walls have one omitted coordinate and a sign on each of the other two axes. Write I_i for the other axes when i is omitted.

**Theorem 1.1 (Eight chambers and twelve walls).**

$$\operatorname{card}\left(Chambers\right) = 8 \land \operatorname{card}\left(Walls\right) = 12$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.chamber_wall_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A signed unit vector in the chamber distinguishes signs. For walls with different omitted axes, a unit vector on an axis retained in just one wall distinguishes the two sets. With the same omitted axis, chamber containment recovers the retained signs.

**Definition 1.2 (Signed coordinate pole).**

$$\forall (i : I), \forall (b : B), \operatorname{pole}\left(i, b\right) = \operatorname{single}\left(i, \operatorname{signed}\left(b, 1\right)\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.pole` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coordinate indexed by i is one for the positive sign and minus one for the negative sign. All other coordinates vanish.

**Theorem 1.3 (Six poles).**

$$\operatorname{card}\left(Poles\right) = 6$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.pole_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Poles is the range of pole over I and B. Its unit points recover both the coordinate and the sign.

**Theorem 1.4 (Two great circles meet in opposite poles).**

$$\forall (i : I), \forall (j : I), \forall (k : I), (i \ne j \land \left(i \ne k \land j \ne k\right)) \Rightarrow (\{x \in E \mid \operatorname{norm}\left(x\right) = 1 \land \left(x_{i} = 0 \land x_{j} = 0\right)\} = \{\operatorname{pole}\left(k, true\right), \operatorname{pole}\left(k, false\right)\})$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.coordinate_circle_intersection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common point has zero coordinates on both omitted axes. Its remaining coordinate has magnitude one.

**Definition 1.5 (Signed cosine and sine parameterization).**

$$\forall (i : I), \forall (j : I), \forall (k : I), (i \ne j \land i \ne k) \Rightarrow (\forall (a : B^{I_{i}}), \forall (t : \mathbb{R}), \operatorname{arc}\left(i, j, k, a, t\right) = \operatorname{signed}\left(\operatorname{a}\left(j\right), \operatorname{cos}\left(t\right)\right) \cdot e_{j} + \operatorname{signed}\left(\operatorname{a}\left(k\right), \operatorname{sin}\left(t\right)\right) \cdot e_{k})$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.arc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The curve has omitted coordinate i. The signs on its j and k coordinates come from the wall assignment, written a(j) and a(k). Here e denotes the standard Euclidean coordinate basis.

**Theorem 1.6 (Each wall is a quarter arc).**

$$\forall (i : I), \forall (j : I), \forall (k : I), (\left(i \ne j \land i \ne k\right) \land j \ne k) \Rightarrow (\forall (a : B^{I_{i}}), \operatorname{wall}\left(i, a\right) = \operatorname{Image}\left(\operatorname{arc}\left(i, j, k, a\right), T\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.wall_eq_arc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The interval T is the closed interval from zero to pi over two. A wall point has a unique inverse cosine parameter for its oriented j coordinate. Its oriented k coordinate is the nonnegative complementary sine.

**Theorem 1.7 (Injectivity on the quarter interval).**

$$\forall (i : I), \forall (j : I), \forall (k : I), (\left(i \ne j \land i \ne k\right) \land j \ne k) \Rightarrow (\forall (a : B^{I_{i}}), \operatorname{InjectiveOn}\left(\operatorname{arc}\left(i, j, k, a\right), T\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.arc_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The oriented j coordinate recovers cosine, which is injective on T.

**Theorem 1.8 (Unit-speed parameterization).**

$$\forall (i : I), \forall (j : I), \forall (k : I), (\left(i \ne j \land i \ne k\right) \land j \ne k) \Rightarrow (\forall (a : B^{I_{i}}), \forall (t : \mathbb{R}), \exists (v : E), \operatorname{HasDerivativeAt}\left(\operatorname{arc}\left(i, j, k, a\right), v, t\right) \land \operatorname{norm}\left(v\right) = 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.unit_speed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every real parameter the curve is differentiable. Its velocity is the sum of two orthogonal signed coordinate vectors with sine and cosine coefficients.

**Theorem 1.9 (Length at any nonnegative radius).**

$$\forall (i : I), \forall (j : I), \forall (k : I), (\left(i \ne j \land i \ne k\right) \land j \ne k) \Rightarrow (\forall (a : B^{I_{i}}), \forall (R : \mathbb{R}), (0 \le R) \Rightarrow (\operatorname{SpeedIntegral}\left(\operatorname{scale}\left(R, \operatorname{arc}\left(i, j, k, a\right)\right), T\right) = R \cdot \frac{\pi}{2}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.scaled_arc_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Length integrates speed over T. Scaling the curve by R multiplies its unit speed by R.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.arc`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.arc_injective`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.chamber_wall_counts`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.coordinate_circle_intersection`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.pole`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.pole_count`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.scaled_arc_length`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.unit_speed`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.wall_eq_arc`
- Dependency: [D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces](SphericalCoordinateFaces.md)
