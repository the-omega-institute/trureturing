# Opposite tetrahedra in the cross-polytope

## Abstract

In the four-dimensional cross-polytope, a labelling of four triangles has its defects on two opposite tetrahedra, and adding the curl of an edge labelling never leaves fewer than four triangles.

There are four classes of two opposite vertices, and in each class the vertices are the two bits. The complex has thirty-two triangles with vertices in three different classes and sixteen tetrahedra (a, b, c, d) with one vertex in each class. All labels are bits, added modulo two.

The curl d1 of an edge labelling has on each triangle the sum of its three edge values, and d2 of a triangle labelling has on each tetrahedron the sum of its four face values. The weight of a triangle labelling is the number of triangles with value one, and defects is the number of tetrahedra on which d2 is one.

The labelling path(x, y, z, t) marks the four triangles crossed on the way from the tetrahedron (x, y, z, t) to the opposite one when the vertices are exchanged one at a time in the order of the classes. The predicate oneOfTheTwo(x, y, z, t, a, b, c, d) says that (a, b, c, d) is one of these two tetrahedra.

The mathematics belongs to OmegaMath, and the theorem below applies its proof.

**Theorem 1.1 (Two opposite tetrahedra cost four triangles).**

$${(\forall x, y, z, t, \left(\left(\operatorname{weight}\left(\operatorname{path}\left(x, y, z, t\right)\right) = 4 \land \operatorname{defects}\left(\operatorname{path}\left(x, y, z, t\right)\right) = 2\right) \land {(\forall a, b, c, d, \operatorname{d2}\left(\operatorname{path}\left(x, y, z, t\right), a, b, c, d\right) = 1 \Leftrightarrow \operatorname{oneOfTheTwo}\left(x, y, z, t, a, b, c, d\right))}\right) \land {(\forall e, 4 \le \operatorname{weight}\left(\operatorname{path}\left(x, y, z, t\right) + \operatorname{d1}\left(e\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/CrossPolytopePath.opposite_tetrahedra_need_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The path labelling has weight four, and its d2 is one on exactly the two tetrahedra. Adding the curl of any edge labelling leaves at least four triangles.

This is Omega.BinaryCochain.monotone_path_sharp.

## References

- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/CrossPolytopePath.opposite_tetrahedra_need_four`
