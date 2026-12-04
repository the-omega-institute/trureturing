# Oriented shortest spins and the Hamilton boundary

## Abstract

For nonzero real triples with nonnegative dot product, the normalized directed Hamilton factor carries the first unit direction to the second and minimizes the sign-independent principal angle among all unit quaternions with that action. For three nonzero real vertices with nonnegative consecutive dots, the cyclic product of the unit edge factors has the same projective representability over every intermediate field between the rationals and reals as the original Hamilton boundary. In the depth-three octant frame, the natural-coordinate vertices give nonzero real rays with strictly positive edge dots, and the least common projective field of the ordered unit products has rational degree 64.

For real coordinate triples p and q, the directed Hamilton factor has scalar part sqrt((p·p)(q·q)) + p·q and vector part p×q. For nonzero p and q with nonnegative dot product, its scalar part and its norm are positive. Write u=p/sqrt(p·p) and v=q/sqrt(q·q) for their unit directions, and R(p,q) for the normalized factor. A pure quaternion has scalar coordinate zero and imaginary coordinates given by its input triple.

The principal angle of a unit quaternion s is 2 arccos(|Re s|). The absolute value makes the angle invariant under the choice of quaternion sign. Boundary multiplication follows the orientation a to b to c to a, with the a-to-b factor acting first on the right.

**Theorem 1.1 (Range of the principal angle).**

$$\forall s: \mathbb{H}[\mathbb{R}], \operatorname{angle}\left(s\right) \in [0, \pi]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.principalAngle_mem_Icc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The formula lies between zero and pi for every real quaternion. On unit quaternions it gives the principal rotation angle in radians.

**Theorem 1.2 (The unit direction of a nonzero ray).**

$$\forall p: \mathbb{R}^{3}, (p \neq 0) \implies \operatorname{direction}\left(p\right) \cdot \operatorname{direction}\left(p\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.direction_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square of the positive normalizing length equals the dot product of the ray representative with itself.

**Theorem 1.3 (The directed Hamilton factor and its normalization).**

$$\forall p, q: \mathbb{R}^{3}, (p \neq 0 \land q \neq 0 \land 0 \le p \cdot q) \implies 0 < \operatorname{edgeScale}\left(p, q\right) \land \operatorname{edge}\left(p, q\right) = \operatorname{edgeScale}\left(p, q\right) \cdot \operatorname{R}\left(p, q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.edge_eq_pos_smul_shortestSpin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scale is positive, so the unit representative has the orientation specified by the cross product p×q and the positive scalar coordinate of the original factor.

**Theorem 1.4 (Minimum principal angle for a directed edge).**

$$\begin{aligned}\forall p, q: \mathbb{R}^{3}, (p \neq 0 \land q \neq 0 \land 0 \le p \cdot q) \implies \\\operatorname{let} u=\operatorname{direction}\left(p\right), v=\operatorname{direction}\left(q\right), r=\operatorname{R}\left(p, q\right) \operatorname{in}\\\operatorname{normSq}\left(r\right) = 1 \land 0 < \operatorname{Re}\left(r\right) \land r \cdot \operatorname{pure}\left(u\right) \cdot \overline{r} = \operatorname{pure}\left(v\right) \land\\(\exists k: \mathbb{R}, 0 < k \land \operatorname{Im}\left(r\right) = k \cdot (u \times v)) \land\\\operatorname{angle}\left(r\right) = \operatorname{arccos}\left(u \cdot v\right) \land\\\forall s: \mathbb{H}[\mathbb{R}], (\operatorname{normSq}\left(s\right) = 1 \land s \cdot \operatorname{pure}\left(u\right) \cdot \overline{s} = \operatorname{pure}\left(v\right)) \implies \operatorname{angle}\left(r\right) \le \operatorname{angle}\left(s\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.shortestSpin_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The aligned quaternion m equals 1 minus the product of the pure destination and pure start, in that order. It intertwines the pure directions and has squared norm 2(1 + u·v). If a unit s conjugates u to v, the real part of s times the conjugate of m equals 2 Re(s). Its absolute value is bounded by the norm of m, so |Re(s)| is at most Re(r). The arccosine is decreasing. For coincident directions the angle and the imaginary vector vanish.

**Theorem 1.5 (The forward tangent direction).**

$$\begin{aligned}\forall p, q: \mathbb{R}^{3}, (p \neq 0 \land q \neq 0 \land 0 \le p \cdot q) \implies \\\operatorname{let} u=\operatorname{direction}\left(p\right), v=\operatorname{direction}\left(q\right) \operatorname{in}\\\exists k: \mathbb{R}, 0 < k \land \operatorname{Im}\left(\operatorname{R}\left(p, q\right)\right) \times u = k \cdot (v - (u \cdot v) \cdot u)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.shortestSpin_axis_tangent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cross the imaginary vector with the start direction. The result is a positive multiple of the projection of the destination onto the tangent plane at the start.

**Theorem 1.6 (The ordered boundary is a unit quaternion).**

$$\forall a, b, c: \mathbb{R}^{3}, (a \neq 0 \land b \neq 0 \land c \neq 0 \land 0 \le a \cdot b \land 0 \le b \cdot c \land 0 \le c \cdot a) \implies \operatorname{normSq}\left(\operatorname{shortestBoundary}\left(a, b, c\right)\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.shortestBoundary_normSq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The boundary spin is the c-to-a factor times the product of the b-to-c and a-to-b factors.

**Theorem 1.7 (Positive scaling of the boundary).**

$$\forall a, b, c: \mathbb{R}^{3}, (a \neq 0 \land b \neq 0 \land c \neq 0 \land 0 \le a \cdot b \land 0 \le b \cdot c \land 0 \le c \cdot a) \implies \exists k: \mathbb{R}, 0 < k \land \operatorname{boundary}\left(a, b, c\right) = k \cdot \operatorname{shortestBoundary}\left(a, b, c\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.boundary_eq_pos_smul_shortestBoundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive edge scales multiply because real scalars commute with Hamilton multiplication.

**Theorem 1.8 (Projective coefficients under unit edge normalization).**

$$\begin{aligned}\forall K: \operatorname{IntermediateField}\left(\mathbb{Q}, \mathbb{R}\right), \forall a, b, c: \mathbb{R}^{3}, (a \neq 0 \land b \neq 0 \land c \neq 0 \land 0 \le a \cdot b \land 0 \le b \cdot c \land 0 \le c \cdot a) \implies \\\operatorname{HasProjectiveCoefficients}\left(K, \operatorname{boundary}\left(a, b, c\right)\right) \iff \operatorname{HasProjectiveCoefficients}\left(K, \operatorname{shortestBoundary}\left(a, b, c\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.boundary_coefficients_iff_shortestBoundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Projective representability asks for a nonzero real scale that puts all four coordinates in K. The boundary scale is absorbed into that real factor.

The frame is the ordered list of faces after three edge-sum subdivisions of the coordinate octant. Its vertices have natural-number coordinates, embedded first in the rationals and then in the reals. Write a, b and c for these real coordinates on a face t. Write B(t) for their ordered unit boundary and K(t) for the field generated by their three positive pair-norm radicals.

**Theorem 1.9 (Strictly positive dots on frame faces).**

$$\forall t: Triangle, (t \in frame) \implies 0 < a \cdot b \land 0 < b \cdot c \land 0 < c \cdot a$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.frame_edge_dots_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each listed face has positive dot product on all three directed edges, which also implies that all three real vertex vectors are nonzero.

**Theorem 1.10 (Positive scaling on the depth-three frame).**

$$\forall t: Triangle, (t \in frame) \implies \exists k: \mathbb{R}, 0 < k \land \operatorname{hamiltonBoundary}\left(t\right) = k \cdot \operatorname{B}\left(t\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.hamiltonBoundary_eq_pos_smul_frameShortestBoundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in the frame supplies the three strictly positive dots and nonzero vertices needed for the positive scaling of the ordered boundary.

**Theorem 1.11 (Least fields of individual frame boundaries).**

$$\begin{aligned}(\forall t: Triangle, (t \in frame) \implies \forall K: \operatorname{IntermediateField}\left(\mathbb{Q}, \mathbb{R}\right), (\operatorname{K}\left(t\right) \le K \iff \operatorname{HasProjectiveCoefficients}\left(K, \operatorname{B}\left(t\right)\right))) \land\\\operatorname{length}\left(frame\right) = 64 \land \operatorname{counts}\left([1, 2, 4]\right) = [1, 21, 42]\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.frame_shortestBoundary_field_histogram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each degree in the displayed list, the count is the number of frame entries whose field K(t) has that degree over the rationals. Positive boundary scaling transfers the existing radical-field criterion and its counts to the unit products.

**Theorem 1.12 (The least common field of the frame boundaries).**

$$\begin{aligned}(\forall K: \operatorname{IntermediateField}\left(\mathbb{Q}, \mathbb{R}\right), (L \le K \iff \forall t: Triangle, (t \in frame) \implies \operatorname{HasProjectiveCoefficients}\left(K, \operatorname{B}\left(t\right)\right))) \land\\{}[L:\mathbb{Q}] = 64\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.frame_common_shortestBoundary_field` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here L is generated over the rationals by the square roots of the primes 2, 3, 5, 7, 11 and 13. It is the least intermediate field over which all the frame boundaries are projectively representable.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.boundary_coefficients_iff_shortestBoundary`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.boundary_eq_pos_smul_shortestBoundary`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.direction_unit`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.edge_eq_pos_smul_shortestSpin`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.frame_common_shortestBoundary_field`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.frame_edge_dots_pos`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.frame_shortestBoundary_field_histogram`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.hamiltonBoundary_eq_pos_smul_frameShortestBoundary`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.principalAngle_mem_Icc`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.shortestBoundary_normSq`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.shortestSpin_axis_tangent`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.shortestSpin_spec`
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields](OctantFrameProjectiveFields.md)
