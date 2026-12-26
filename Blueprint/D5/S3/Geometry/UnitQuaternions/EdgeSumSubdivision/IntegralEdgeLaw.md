# The edge law for integral edge-sum faces

## Abstract

For the form given by the sum of squares plus t times the squared coordinate sum, the product of the norms of two vertices of an iterated edge-sum face is a square exactly when both labels are absent from the address.

The standard basis of an integer lattice is subdivided repeatedly by the central child and the corner children of a labelled tuple. The lengths are measured by an integral quadratic form that is invariant under permutations of the coordinates.

**Definition 1.1 (The integral quadratic form).**

$$\begin{aligned}\forall I: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] \forall t: \mathbb{N}, \forall x, y: I \to \mathbb{Z}, \\\operatorname{form}\left(t, x, y\right) = (\sum_{k\in I} x\left(k\right) \cdot y\left(k\right)) + t \cdot (\sum_{k\in I} x\left(k\right)) \cdot (\sum_{k\in I} y\left(k\right))\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw.form` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the symmetric bilinear form of the quadratic form ∑ x(k)² + t(∑ x(k))² on the integer vectors with coordinates labelled by I. For t = 0 it is the standard inner product.

**Definition 1.2 (The standard basis as root).**

$$\begin{aligned}\forall I: \operatorname{Type}, [\operatorname{DecidableEq}\left(I\right)] \forall i, k: I, \\\operatorname{standardRoot}\left(i, k\right) = (\operatorname{if} i = k \operatorname{then} 1 \operatorname{else} 0)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw.standardRoot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vector standardRoot(i) is the i-th vector of the standard basis. For three labels the root is the coordinate octant.

**Theorem 1.3 (The edge law in integers).**

$$\begin{aligned}\forall I: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] \forall t: \mathbb{N}, \forall w: \operatorname{List}\left(\operatorname{Option}\left(I\right)\right), \forall i, j: I, \\i \ne j \implies\\\operatorname{let} p:= \operatorname{face}\left(\operatorname{standardRoot}, w, i\right), \operatorname{let} q:= \operatorname{face}\left(\operatorname{standardRoot}, w, j\right);\\0 \le \operatorname{form}\left(t, p, q\right) \land\\(\operatorname{form}\left(t, p, p\right) = \operatorname{form}\left(t, q, q\right) \Leftrightarrow \left(\left(\neg \operatorname{some}\left(i\right) \in w\right) \land \left(\neg \operatorname{some}\left(j\right) \in w\right)\right)) \land\\(\operatorname{form}\left(t, p, p\right) = \operatorname{form}\left(t, q, q\right) \implies p - q = (-1)^{\operatorname{count}\left(\operatorname{none}, w\right)} \cdot (\operatorname{standardRoot}\left(i\right) - \operatorname{standardRoot}\left(j\right)) \land\\\operatorname{form}\left(t, p, p\right) \cdot \operatorname{form}\left(t, q, q\right) = \left(\operatorname{form}\left(t, p, q\right) + 1\right)^{2}) \land\\(\operatorname{form}\left(t, p, p\right) \ne \operatorname{form}\left(t, q, q\right) \implies\\\operatorname{form}\left(t, p, q\right)^{2} < \operatorname{form}\left(t, p, p\right) \cdot \operatorname{form}\left(t, q, q\right) \land \operatorname{form}\left(t, p, p\right) \cdot \operatorname{form}\left(t, q, q\right) < \left(\operatorname{form}\left(t, p, q\right) + 1\right)^{2}) \land\\(\operatorname{IsSquare}\left(\operatorname{form}\left(t, p, p\right) \cdot \operatorname{form}\left(t, q, q\right)\right) \Leftrightarrow \operatorname{form}\left(t, p, p\right) = \operatorname{form}\left(t, q, q\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw.form_edge_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer vectors p and q are the vertices with the labels i and j of the face at the address w. Two vertices have equal norms exactly when neither of their labels has occurred as a corner letter. In this case p − q is the difference of the two basis vectors, multiplied by −1 for each of the count(none,w) central letters of the address, and the product of the norms is the square of ⟨p,q⟩ + 1. In all other cases the product lies strictly between two consecutive squares. In particular the product of the two norms is a perfect square exactly when the two norms are equal.

A real inner product space contains vectors with the inner products 1 + t for equal labels and t for different labels, for example the vectors with coordinates x(k) and one further coordinate √t ∑ x(k). These vectors form a tame tuple, and the additive map that sends the standard basis to them carries the integer faces to the faces of the tame tuple. The gap law for tame tuples gives 0 < |p||q| − ⟨p,q⟩ < 1 for different norms and |p||q| = ⟨p,q⟩ + 1 for equal norms. Squaring, with ⟨p,q⟩ ≥ 0, gives the inequalities and the equation in integers.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw.form`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw.form_edge_law`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw.standardRoot`
- Dependency: [D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw](GapLaw.md)
