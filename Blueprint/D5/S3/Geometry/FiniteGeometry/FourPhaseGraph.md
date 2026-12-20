# The Four-Phase Coordinate Graph

## Abstract

The cyclic phase graph with one four-cycle in each coordinate.

Let I be a type of coordinates with decidable equality. The vertex space is the set of functions from I to the integers modulo four.

**Definition 1.1 (Signed unit step).**

$$\forall (i : I), \forall (s : Bool), \forall (j : I), \operatorname{step}\left(i, s\right)\left(j\right) = \operatorname{if}\left((i = j)\right) \operatorname{then}\left((\operatorname{if}\left(s\right) \operatorname{then}\left(1\right) \operatorname{else}\left(-1\right))\right) \operatorname{else}\left(0\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A step is supported at its named coordinate. The Boolean sign chooses one or negative one.

**Definition 1.2 (Adjacency by one coordinate step).**

$$\forall (x : (Z/4Z)^{I}), \forall (y : (Z/4Z)^{I}), \operatorname{Adj}\left(x, y\right) \Leftrightarrow (\exists (i : I), \exists (s : Bool), y = x + \operatorname{step}\left(i, s\right))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each vertex the edges change one coordinate by a single signed phase step.

**Theorem 1.3 (The local degree).**

$$\forall (x : (Z/4Z)^{I}), \operatorname{card}\left(\{y \mid \operatorname{Adj}\left(x, y\right)\}\right) = 2 \times \operatorname{card}\left(I\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.neighbor_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For this theorem I is finite. Each ordered pair of a coordinate and a sign gives a distinct neighbor. There are six neighbors when the index type has three elements.

**Definition 1.4 (Coordinate symmetry from its three parameters).**

$$\forall (\sigma : \operatorname{Perm}\left(I\right)), \forall (r : Bool^{I}), \forall (t : (Z/4Z)^{I}), \forall (z : (Z/4Z)^{I}), \forall (j : I), \operatorname{coordinateSymmetry}\left(\sigma, r, t\right)\left(z\right)_{j} = t_{j} + (\operatorname{if}\left(r_{j}\right) \operatorname{then}\left(-z_{\left(\sigma^{-1}\right)\left(j\right)}\right) \operatorname{else}\left(z_{\left(\sigma^{-1}\right)\left(j\right)}\right))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.coordinateSymmetry` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Permute the input coordinates, apply the specified independent reflections, then add the translation vector.

**Theorem 1.5 (The three-coordinate symmetry count).**

$$\operatorname{card}\left(\{f \mid \exists (\sigma : \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right)), \exists (r : Bool^{\operatorname{Fin}\left(3\right)}), \exists (t : (Z/4Z)^{\operatorname{Fin}\left(3\right)}), f = \operatorname{coordinateSymmetry}\left(\sigma, r, t\right)\}\right) = 3072$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.coordinate_symmetry_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate each map at the zero vertex and the positive unit steps to recover its translation, permutation and reflections. The count is for these coordinate symmetries.

**Theorem 1.6 (Coordinate symmetries act transitively on ordered edges).**

$$\forall (x : (Z/4Z)^{I}), \forall (y : (Z/4Z)^{I}), \forall (u : (Z/4Z)^{I}), \forall (v : (Z/4Z)^{I}), \left(\operatorname{Adj}\left(x, y\right) \land \operatorname{Adj}\left(u, v\right)\right) \Rightarrow (\exists (\sigma : \operatorname{Perm}\left(I\right)), \exists (r : Bool^{I}), \exists (t : (Z/4Z)^{I}), \exists (f : \operatorname{Equiv}\left((Z/4Z)^{I}, (Z/4Z)^{I}\right)), (\forall (z : (Z/4Z)^{I}), \forall (j : I), f\left(z\right)_{j} = t_{j} + (\operatorname{if}\left(r_{j}\right) \operatorname{then}\left(-z_{\left(\sigma^{-1}\right)\left(j\right)}\right) \operatorname{else}\left(z_{\left(\sigma^{-1}\right)\left(j\right)}\right))) \land \left((\forall (a : (Z/4Z)^{I}), \forall (b : (Z/4Z)^{I}), \operatorname{Adj}\left(f\left(a\right), f\left(b\right)\right) \Leftrightarrow \operatorname{Adj}\left(a, b\right)) \land \left(f\left(x\right) = u \land f\left(y\right) = v\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.ordered_edge_transitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Permute the changed coordinates to align the two edges. Reflect the signs when the directions differ and translate to align the first endpoints. This bijection preserves adjacency in both directions.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.coordinateSymmetry`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.coordinate_symmetry_count`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.graph`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.neighbor_count`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.ordered_edge_transitive`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FourPhaseGraph.step`
