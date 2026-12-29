# Binary labellings on an annulus

## Abstract

On the octahedron without two opposite faces, the sum around one great circle decides whether a labelling is a gradient, and no contraction exists.

The octahedron has three classes of two opposite vertices, and in each class the vertices are the two bits. Edges join vertices of different classes. The eight faces (a, b, c) take one vertex from each class, and the face opposite to (x, y, z) has the three opposite vertices. All labels are bits, added modulo two.

The gradient d0 of a vertex labelling has on each edge the sum of its two end values, and the curl d1 of an edge labelling has on each face the sum of its three edge values. The weight of an edge labelling is the number of edges with value one.

The annulus keeps all vertices and edges and removes the faces (x, y, z) and its opposite. The predicate closed(f) says that the curl of f is zero on the six faces that remain. The great circle consists of the four edges between the first two classes, and circle(f) is the sum of f over them. The labelling crossing(x, y, z) has value one on three edges, one of each great circle.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Gradients on the annulus).**

$${(\forall x, y, z, f, {(\exists g, f = \operatorname{d0}\left(g\right))} \Leftrightarrow \left(\operatorname{closed}\left(f\right) \land \operatorname{circle}\left(f\right) = 0\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus.gradient_iff_even_circle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Four edge values decide the question once the six faces are known to be closed.

This is Omega.BinaryCochain.gradient_iff_closedOff_even.

**Theorem 1.2 (The only other class).**

$${(\forall x, y, z, f, {(\exists g, f + \operatorname{d0}\left(g\right) = \operatorname{crossing}\left(x, y, z\right))} \Leftrightarrow \left(\operatorname{closed}\left(f\right) \land \operatorname{circle}\left(f\right) = 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus.crossing_class_iff_odd_circle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Up to gradients there are two closed labellings: zero and the crossing labelling.

This is Omega.BinaryCochain.crossing_iff_closedOff_odd.

**Theorem 1.3 (An odd circle costs three edges).**

$${(\forall x, y, z, f, \left(\operatorname{closed}\left(f\right) \land \operatorname{circle}\left(f\right) = 1\right) \Rightarrow {(\forall g, 3 \le \operatorname{weight}\left(f + \operatorname{d0}\left(g\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus.odd_circle_needs_three_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weight counts all twelve edges. No gradient brings it below three.

This is Omega.BinaryCochain.three_le_of_odd_circle.

**Theorem 1.4 (The annulus has no contraction).**

$$\neg {({(\exists h, k, {(\forall e, \operatorname{d0}\left(\operatorname{h}\left(e\right)\right) + \operatorname{k}\left(\operatorname{d1}\left(e\right)\right) = e)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus.no_contraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here h sends edge labellings to vertex labellings, and k sends labellings of the six kept faces to edge labellings. The removed faces are those with all three bits zero and with all three bits one. The maps are arbitrary. They need not respect addition, and k need not send zero to zero. Here d1(e) is restricted to the six kept faces.

This is Omega.BinaryCochain.band_no_contraction.

## References

- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus.crossing_class_iff_odd_circle`
- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus.gradient_iff_even_circle`
- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus.no_contraction`
- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/OctahedronAnnulus.odd_circle_needs_three_edges`
