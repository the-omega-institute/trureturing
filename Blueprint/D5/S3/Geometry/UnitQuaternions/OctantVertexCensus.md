# Vertex count in the octant edge-sum subdivision

## Abstract

The octant edge-sum subdivision has a closed vertex count and rigid positive-ray representatives.

The initial ordered triangle is the coordinate octant with vertices (1,0,0), (0,1,0) and (0,0,1). The subdivision retains the integer triples at each stage. The depth-three mesh underlies the coefficient-field calculation for Appendix G.8 of Omega Unification. https://github.com/the-omega-institute/trureturing-requests/issues/1385#issuecomment-7395777036

**Definition 1.1 (Ordered subdivision).**

$$\begin{aligned}\operatorname{F}\left(0, t\right) = [t]\\\operatorname{F}\left(n + 1, t\right) = \operatorname{flatMap}\left(split, \operatorname{F}\left(n, t\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.faces` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every natural depth n and ordered triangle t, F(n,t) is the list of its leaves. The production split replaces each triangle (a,b,c) in order by (a,p,r), (p,b,q), (r,q,c) and (p,q,r), where p=a+b, q=b+c and r=c+a. The operation flatMap applies the split to each leaf and concatenates the four-child lists.

**Definition 1.2 (Actual integer vertices).**

$$\operatorname{V}\left(n\right) = \operatorname{vertexSet}\left(\operatorname{F}\left(n, root\right)\right)$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.verticesAtDepth` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each natural depth n, collect the three ordered vertices of every face of F(n,root) and deduplicate triples by equality. The resulting finite set is V(n).

**Definition 1.3 (Positive proportionality).**

$$\operatorname{R}\left(u, v\right) \iff \exists k, l \in \mathbb{N}, 0<k \land 0<l \land k \cdot u = l \cdot v$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.SamePositiveRay` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For nonnegative integer triples u and v, R(u,v) means that positive integer multipliers k and l give equal triples. For the nonzero subdivision vertices this is equality of positive rays.

**Theorem 1.4 (Face count).**

$$\forall n \in \mathbb{N}, t: Triangle, \operatorname{length}\left(\operatorname{F}\left(n, t\right)\right) = 4^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.faces_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The list starts with one face at depth zero. Every split contributes four faces, giving four to the power n for every starting triangle. At depth three and the coordinate root, this is the production frame of 64 ordered faces.

**Theorem 1.5 (Vertex census).**

$$\forall n \in \mathbb{N}, \operatorname{card}\left(\operatorname{V}\left(n\right)\right) = \frac{\left(2^{n} + 1\right) \cdot \left(2^{n} + 2\right)}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.verticesAtDepth_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four children are injective linear images of the depth-n mesh, described by one dominant coordinate in each corner and the three triangle inequalities in the center. Distinct corner children meet in their common midpoint. Where a corner meets the center, both subdivisions use the same integer sums along the edge, so the overlap is exactly the shared edge subdivision.

Each edge has two to the power n plus one vertices, and the three edges meet at their endpoints. The overlap of the center with the union of the corners thus has three times two to the power n vertices. The four child counts overcount by that number and the three corner midpoints. The resulting recurrence with three initial vertices gives the displayed formula.

At depth three, deduplicating the vertex list of the production frame gives the same set V(3). The two factors in the numerator are then 9 and 10, yielding the 45 integer triples in the book's frame.

**Theorem 1.6 (Unique ray representatives across depths).**

$$\forall m, n \in \mathbb{N}, u, v: Vertex, u \in \operatorname{V}\left(m\right) \Rightarrow v \in \operatorname{V}\left(n\right) \Rightarrow \operatorname{R}\left(u, v\right) \Rightarrow u = v$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.positive_ray_representative_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a common depth, compare the child cones containing the two triples. Within one child, the injective linear map pulls positive proportionality back to the preceding depth. Across two corners, the common ray is the shared midpoint ray. On a corner and central boundary, the exact edge gluing moves the corner representative into the central child, where the induction applies. Positive multipliers permit cancellation and preserve the cone conditions.

Every vertex remains in later subdivisions because some corner child retains it. Both representatives therefore occur at the larger of their two depths, where the same-depth argument proves equality.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.SamePositiveRay`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.faces`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.faces_length`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.positive_ray_representative_unique`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.verticesAtDepth`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.verticesAtDepth_card`
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame](OctantEdgeSumFrame.md)
