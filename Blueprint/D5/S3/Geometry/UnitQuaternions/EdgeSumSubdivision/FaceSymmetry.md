# Coordinate symmetries of edge-sum faces

## Abstract

The coordinate permutations that preserve an iterated edge-sum face are the permutations that fix every corner label of its address.

The coordinates of an integer lattice are labelled by a finite set, and the standard basis is subdivided repeatedly into central and corner children. A permutation of the labels permutes the faces of this subdivision. The theorem determines which permutations preserve a given face.

**Theorem 1.1 (The symmetry group of a face).**

$$\begin{aligned}\forall I: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] \forall w: \operatorname{List}\left(\operatorname{Option}\left(I\right)\right), \\\operatorname{let} F:= \{\operatorname{face}\left(\operatorname{standardRoot}, w, i\right): i\in I\};\\(\forall s \in \operatorname{Perm}\left(I\right),\; \{x \circ s^{-1}: x \in F\} = F \Leftrightarrow \left(\forall k \in I,\; \operatorname{some}\left(k\right) \in w \Rightarrow s\left(k\right) = k\right)) \land\\\operatorname{card}\left(\{s: \operatorname{Perm}\left(I\right)\mid \{x \circ s^{-1}: x \in F\} = F\}\right) = (\operatorname{card}\left(I\right) - \operatorname{card}\left(\{k\in I\mid \operatorname{some}\left(k\right) \in w\}\right))!\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/FaceSymmetry.face_symmetry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A permutation s of the labels acts on integer vectors by permuting their coordinates, x ↦ x∘s⁻¹, and sends the i-th basis vector to the basis vector with the label s(i). F is the vertex set of the face at the address w. The first statement determines the permutations that map F onto itself: they are the permutations that fix every corner label of the address. If r different corner labels occur in w, there are (n−r)! of them, where n is the number of labels. The order in which the letters occur, their multiplicities and the central letters are irrelevant.

For a triangle the symmetry group has the order 6 if no corner letter occurs, 2 if exactly one label occurs, and 1 if at least two labels occur.

A coordinate permutation carries the face at an address to the face at the address with permuted corner letters. This gives one direction. Conversely, let s preserve F. Then s permutes the vertices of the face, say by a permutation r of the labels. Coordinate permutations preserve the standard norm. By the edge law a vertex whose label occurs in the address is the only vertex of the face with its norm, so r fixes the labels that occur in the address. By the first direction, r and s have the same effect on every vertex of the face. The vertices of the face determine the root, because the parent of a child can be recovered up to a division by an integer. So r and s have the same effect on the standard basis, and r = s.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/FaceSymmetry.face_symmetry`
- Dependency: [D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw](IntegralEdgeLaw.md)
