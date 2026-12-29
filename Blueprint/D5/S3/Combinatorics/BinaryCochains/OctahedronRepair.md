# Repairing curl on the octahedron

## Abstract

On the octahedron, an edge labelling with curl on two opposite faces needs at least three edges, and three halves of the defects always suffice.

The octahedron has three classes of two opposite vertices, and in each class the vertices are the two bits. Edges join vertices of different classes. The eight faces (a, b, c) take one vertex from each class, and the face opposite to (x, y, z) has the three opposite vertices. All labels are bits, added modulo two.

The gradient d0 of a vertex labelling has on each edge the sum of its two end values, and the curl d1 of an edge labelling has on each face the sum of its three edge values. The weight of an edge labelling is the number of edges with value one, and defects is the number of faces with curl one.

For each face (x, y, z), crossing(x, y, z) is a fixed edge labelling with three edges. The predicate oneOfTheTwoFaces(x, y, z, a, b, c) says that (a, b, c) is the face (x, y, z) or the opposite face.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The three edges of the crossing labelling).**

$${(\forall x, y, z, \operatorname{edgesWithValueOne}\left(\operatorname{crossing}\left(x, y, z\right), \operatorname{edge}\left(\operatorname{opposite}\left(x\right), \operatorname{opposite}\left(y\right)\right), \operatorname{edge}\left(\operatorname{opposite}\left(x\right), z\right), \operatorname{edge}\left(y, z\right)\right) \land {(\forall a, b, c, \operatorname{d1}\left(\operatorname{crossing}\left(x, y, z\right), a, b, c\right) = 1 \Leftrightarrow \operatorname{oneOfTheTwoFaces}\left(x, y, z, a, b, c\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/OctahedronRepair.crossing_edges_and_curl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The value is one exactly on the edge from the opposite of x to the opposite of y, on the edge from the opposite of x to z, and on the edge from y to z. The curl is one exactly on the face (x, y, z) and on the opposite face.

This is Omega.BinaryCochain.crossing_support together with Omega.BinaryCochain.d1_crossing.

**Theorem 1.2 (Labellings with two opposite defects form one class).**

$${(\forall x, y, z, f, {(\forall a, b, c, \operatorname{d1}\left(f, a, b, c\right) = 1 \Leftrightarrow \operatorname{oneOfTheTwoFaces}\left(x, y, z, a, b, c\right))} \Leftrightarrow {(\exists g, f + \operatorname{d0}\left(g\right) = \operatorname{crossing}\left(x, y, z\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/OctahedronRepair.opposite_defects_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of two edge labellings means equality on every edge.

This is Omega.BinaryCochain.antipodal_defects_iff.

**Theorem 1.3 (Two opposite defects cost three edges).**

$${(\forall x, y, z, f, {(\forall a, b, c, \operatorname{d1}\left(f, a, b, c\right) = 1 \Leftrightarrow \operatorname{oneOfTheTwoFaces}\left(x, y, z, a, b, c\right))} \Rightarrow \left({(\exists g, f + \operatorname{d0}\left(g\right) = \operatorname{crossing}\left(x, y, z\right) \land \operatorname{weight}\left(f + \operatorname{d0}\left(g\right)\right) = 3)} \land {(\forall g, 3 \le \operatorname{weight}\left(f + \operatorname{d0}\left(g\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/OctahedronRepair.opposite_defects_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The minimum over all gradients is three, and it is reached at the crossing labelling.

This is Omega.BinaryCochain.antipodal_minimum.

**Theorem 1.4 (The best repair ratio on the octahedron).**

$${(\forall p, q, {(\forall f, {(\exists g, q \cdot \operatorname{weight}\left(f + \operatorname{d0}\left(g\right)\right) \le p \cdot \operatorname{defects}\left(f\right))})} \Leftrightarrow 3 \cdot q \le 2 \cdot p)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/OctahedronRepair.repair_ratio_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The numbers p and q are natural. For positive q the ratio p/q = 3/2 is therefore the least one for which every labelling has a gradient that leaves at most p/q edges per defect.

This is Omega.BinaryCochain.repair_ratio_iff.

## References

- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/OctahedronRepair.crossing_edges_and_curl`
- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/OctahedronRepair.opposite_defects_iff`
- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/OctahedronRepair.opposite_defects_minimum`
- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/OctahedronRepair.repair_ratio_iff`
