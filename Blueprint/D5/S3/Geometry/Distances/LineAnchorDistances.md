# Squared distances on a line, read on some pairs

## Abstract

Squared distances to two different anchors determine positions on a line up to shift and reflection, while the edges of a tree do not show a repeated position.

For integer positions s let dist(s, i, j) = (s(i) - s(j))^2, and let coord(s, p, q, i) = dist(s, p, i) + dist(s, p, q) - dist(s, q, i). A tree with the vertices 0, ..., n + 2 is given by the parent of every vertex except 0, and the parent comes earlier in the numbering.

simple has the coefficients 0, 1, 2, 3, -1 and repeated has 0, 1, 2, -3, 1 at the points 0 to 4. edge(i, j) says that i and j belong to the same one of the triangles 0, 1, 2 and 0, 3, 4. im(s, a, d) and re(s, a, d) are the imaginary and the real part of (a + ix)(a + iy)(a + iz) for the differences x, y, z of d s around the triangle 0, 3, 4.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Two anchors at different positions give all squared distances).**

$${(\forall s, p, q, {(\forall i, \operatorname{coord}\left(s, p, q, i\right) = 2 \cdot \left(\operatorname{s}\left(q\right) - \operatorname{s}\left(p\right)\right) \cdot \left(\operatorname{s}\left(i\right) - \operatorname{s}\left(p\right)\right))} \land {(\forall i, j, 4 \cdot \operatorname{dist}\left(s, p, q\right) \cdot \operatorname{dist}\left(s, i, j\right) = \left(\operatorname{coord}\left(s, p, q, i\right) - \operatorname{coord}\left(s, p, q, j\right)\right)^{2})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/LineAnchorDistances.distances_from_two_anchors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If p and q have the same position, both sides of the second equation are zero.

These are Omega.TwoAnchors.coordinate_eq and distance_eq.

**Theorem 1.2 (The positions up to a shift and a reflection).**

$${(\forall s, t, p, q, \left(\operatorname{s}\left(p\right) \ne \operatorname{s}\left(q\right) \land {(\forall i, \operatorname{dist}\left(s, p, i\right) = \operatorname{dist}\left(t, p, i\right) \land \operatorname{dist}\left(s, q, i\right) = \operatorname{dist}\left(t, q, i\right))}\right) \Rightarrow {(\exists c, {(\forall i, \operatorname{t}\left(i\right) = c + \operatorname{s}\left(i\right))} \lor {(\forall i, \operatorname{t}\left(i\right) = c - \operatorname{s}\left(i\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/LineAnchorDistances.positions_up_to_shift_and_reflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two anchors must have different positions.

This is Omega.TwoAnchors.shift_or_reflection.

**Theorem 1.3 (A tree does not show a repeated position).**

$${(\forall n, tree, {(\exists s, t, \left(\operatorname{injective}\left(s\right) \land {(\exists i, j, \left(\left(i < 3 \land j < 3\right) \land i \ne j\right) \land \operatorname{t}\left(i\right) = \operatorname{t}\left(j\right))}\right) \land {(\forall i, \left(1 \le i \land i \le n + 2\right) \Rightarrow \operatorname{dist}\left(s, i, \operatorname{tree}\left(i\right)\right) = \operatorname{dist}\left(t, i, \operatorname{tree}\left(i\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/LineAnchorDistances.tree_distances_hide_repetition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

tree(i) is the parent of the vertex i. injective(s) says that s takes different values at different vertices.

This is Omega.TreeDistances.edges_do_not_detect_repetition.

**Theorem 1.4 (Two triangles do not show a repeated position).**

$$\left({(\forall d, i, j, \operatorname{edge}\left(i, j\right) \Rightarrow \operatorname{dist}\left(d \cdot simple, i, j\right) = \operatorname{dist}\left(d \cdot repeated, i, j\right))} \land \operatorname{injective}\left(simple\right)\right) \land \operatorname{repeated}\left(1\right) = \operatorname{repeated}\left(4\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/LineAnchorDistances.triangle_distances_hide_repetition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

injective(simple) says that the five coefficients at the points 0 to 4 are different, so the first placement has five different positions for d different from zero.

These are Omega.CubicAmbiguity.distances_agree and repeated_and_simple.

**Theorem 1.5 (The orientation separates only in third order).**

$${(\forall a, d, \left(\left(\operatorname{im}\left(simple, a, d\right) = -\left(12 \cdot d^{3}\right) \land \operatorname{im}\left(repeated, a, d\right) = 12 \cdot d^{3}\right) \land \operatorname{re}\left(simple, a, d\right) = \operatorname{re}\left(repeated, a, d\right)\right) \land \left(\left(0 \le d \land 4 \cdot d \le a\right) \Rightarrow \left(a^{6} \le \left(a^{2} + 9 \cdot d^{2}\right) \cdot \left(a^{2} + 16 \cdot d^{2}\right) \cdot \left(a^{2} + d^{2}\right) \land 128 \cdot \left(a^{2} + 9 \cdot d^{2}\right) \cdot \left(a^{2} + 16 \cdot d^{2}\right) \cdot \left(a^{2} + d^{2}\right) \le 425 \cdot a^{6}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/LineAnchorDistances.triangle_orientation_of_third_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two placements have opposite imaginary parts and equal real parts. The last clause bounds the product of the three squared moduli.

These are Omega.CubicAmbiguity.second_triangle and denominator_bounds.

## References

- Truth anchor: `D5/S3/Geometry/Distances/LineAnchorDistances.distances_from_two_anchors`
- Truth anchor: `D5/S3/Geometry/Distances/LineAnchorDistances.positions_up_to_shift_and_reflection`
- Truth anchor: `D5/S3/Geometry/Distances/LineAnchorDistances.tree_distances_hide_repetition`
- Truth anchor: `D5/S3/Geometry/Distances/LineAnchorDistances.triangle_distances_hide_repetition`
- Truth anchor: `D5/S3/Geometry/Distances/LineAnchorDistances.triangle_orientation_of_third_order`
