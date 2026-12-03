# Neighborhoods at lattice vertices

## Abstract

Neighborhoods at lattice vertices.

Write H_n for the normalized hull, R_n for the radius-(n+1) erosion ring, N_n(p) for the number of sites of R_n in the closed radius-n lattice box about p, and J_n(p) for the count in the same box using all hull sites. Both counts include the center when it belongs to the counted set. Put Q(n)=2n²+2n+1 and E_n=extremePoints ℝ H_n.

**Theorem 1.1 (Both closed counts at an extreme site).**

$$\forall n \in \mathbb{N},\; \forall p \in (\mathbb{Z} \times \mathbb{Z}),\; ((\operatorname{embed}\left(p\right) \in \operatorname{E}\left(n\right)) \implies ((\operatorname{N}\left(n, p\right) = \operatorname{Q}\left(n\right)) \land (\operatorname{J}\left(n, p\right) = \operatorname{Q}\left(n\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.vertex_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A zonotope extreme point uses endpoints of the generator segments, giving an integral representation. This representation supplies the lower bound. Extremality excludes simultaneous opposite neighbors, giving the upper bound in the hull. It also ensures the hull and ring neighbor sets coincide at that center.

**Theorem 1.2 (An extreme lattice site belongs to the ring).**

$$\forall n \in \mathbb{N},\; \forall p \in (\mathbb{Z} \times \mathbb{Z}),\; ((\operatorname{embed}\left(p\right) \in \operatorname{E}\left(n\right)) \implies (p \in \operatorname{R}\left(n\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.vertex_mem_ring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The center is a hull neighbor of itself. At an extreme site the neighbor sets agree, so the center belongs to the ring.

**Theorem 1.3 (A lattice extreme point exists at every radius).**

$$\forall n \in \mathbb{N},\; \exists p \in (\mathbb{Z} \times \mathbb{Z}),\; (\operatorname{embed}\left(p\right) \in \operatorname{E}\left(n\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.exists_lattice_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hull is the convex hull of the finite sums of its generator endpoints, translated by the normalization vector. Compactness and nonemptiness give an extreme point, and the endpoint representation makes it integral.

## Lean proof declarations

**Theorem 1.4 (embed_add).**

$$\begin{aligned}\forall\,(a\,b\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}),\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(a\,+\,b)\,=\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,a\,+\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,b\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.embed_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.embed_add`.

**Theorem 1.5 (embed_sum).**

$$\begin{aligned}\forall\,(s\,:\,\mathrm{Finset}\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint})\,(f\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\,\Rightarrow\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}),\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\sum\,d\,\in\,s,\,f\,d)\,=\,\sum\,d\,\in\,s,\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,(f\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.embed_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.embed_sum`.

**Theorem 1.6 (integralRepresentation_mem_hull).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{p\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\\mathrm{MehrdadThinRing}.\mathrm{IntegralRepresentation}\,n\,p\,\Rightarrow\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.integralRepresentation_mem_hull` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.integralRepresentation_mem_hull`.

**Theorem 1.7 (mem_directions).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\iff\\(0\,\leq\,d.1\,\land\,d.1\,\leq\,\mathrm{cast}\,n)\,\land\,(-\mathrm{cast}\,n\,\leq\,d.2\,\land\,d.2\,\leq\,\mathrm{cast}\,n)\,\land\,(0\,<\,d.1\,\lor\,0\,<\,d.2)\,\land\,d.1.\mathrm{natAbs}.\mathrm{Coprime}\,d.2.\mathrm{natAbs}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.mem_directions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.mem_directions`.

**Theorem 1.8 (box_mem).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{p\,q\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,n\,p\,\iff\,(p.1\,-\,\mathrm{cast}\,n\,\leq\,q.1\,\land\,q.1\,\leq\,p.1\,+\,\mathrm{cast}\,n)\,\land\,p.2\,-\,\mathrm{cast}\,n\,\leq\,q.2\,\land\,q.2\,\leq\,p.2\,+\,\mathrm{cast}\,n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.box_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.box_mem`.

**Theorem 1.9 (mem_halfOffsets).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{u\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\u\,\in\,\mathrm{MehrdadThinRing}.\mathrm{halfOffsets}\,n\,\iff\,u\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,n\,0\,\land\,(0\,<\,u.1\,\lor\,u.1\,=\,0\,\land\,0\,<\,u.2)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.mem_halfOffsets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.mem_halfOffsets`.

**Theorem 1.10 (halfOffsets_card).**

$$\forall\,(n\,:\,\mathbb{N}),\,(\mathrm{MehrdadThinRing}.\mathrm{halfOffsets}\,n).\mathrm{card}\,=\,2\,\cdot\,n\,\cdot\,n\,+\,2\,\cdot\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.halfOffsets_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.halfOffsets_card`.

**Theorem 1.11 (decompose_halfOffset).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{u\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\u\,\in\,\mathrm{MehrdadThinRing}.\mathrm{halfOffsets}\,n\,\Rightarrow\\\exists\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,\exists\,k,\,0\,<\,k\,\land\,k\,\leq\,\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d\,\land\,u\,=\,\mathrm{cast}\,k\,\cdot\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.decompose_halfOffset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.decompose_halfOffset`.

**Theorem 1.12 (scaled_mem_box).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\\\forall\,\{k\,:\,\mathbb{Z}\},\,k.\mathrm{natAbs}\,\leq\,\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d\,\Rightarrow\,k\,\cdot\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,n\,0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.scaled_mem_box` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.scaled_mem_box`.

**Theorem 1.13 (scaled_injective).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,e\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\\e\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\,\forall\,\{k\,l\,:\,\mathbb{Z}\},\,k\,\neq\,0\,\Rightarrow\,l\,\neq\,0\,\Rightarrow\,k\,\cdot\,d\,=\,l\,\cdot\,e\,\Rightarrow\,d\,=\,e\,\land\,k\,=\,l\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.scaled_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.scaled_injective`.

**Theorem 1.14 (integralRepresentation_add_offset).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{p\,d\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\}\,\{c\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\,\Rightarrow\,\mathbb{Z}\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\\(\forall\,j\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,0\,\leq\,c\,j\,\land\,c\,j\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,j))\,\Rightarrow\\p\,=\,\mathrm{MehrdadThinRing}.\mathrm{origin}\,n\,+\,\sum\,j\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,c\,j\,\cdot\,j\,\Rightarrow\\\forall\,\{k\,:\,\mathbb{Z}\},\\0\,\leq\,c\,d\,+\,k\,\land\,c\,d\,+\,k\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d)\,\Rightarrow\\\mathrm{MehrdadThinRing}.\mathrm{IntegralRepresentation}\,n\,(p\,+\,k\,\cdot\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.integralRepresentation_add_offset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.integralRepresentation_add_offset`.

**Theorem 1.15 (coefficientMove_bounds).**

$$\begin{aligned}\forall\,\{c\,m\,:\,\mathbb{Z}\}\,\{k\,:\,\mathbb{N}\},\\0\,\leq\,c\,\land\,c\,\leq\,m\,\Rightarrow\\0\,<\,k\,\Rightarrow\\\mathrm{cast}\,k\,\leq\,m\,\Rightarrow\\(0\,\leq\,c\,+\,\mathrm{MehrdadThinRing}.\mathrm{coefficientMove}\,c\,k\,\land\,c\,+\,\mathrm{MehrdadThinRing}.\mathrm{coefficientMove}\,c\,k\,\leq\,m)\,\land\\\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{coefficientMove}\,c\,k).\mathrm{natAbs}\,\leq\,m\,\land\,\mathrm{MehrdadThinRing}.\mathrm{coefficientMove}\,c\,k\,\neq\,0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.coefficientMove_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.coefficientMove_bounds`.

**Theorem 1.16 (coefficientMove_inj).**

$$\forall\,\{c\,:\,\mathbb{Z}\}\,\{k\,l\,:\,\mathbb{N}\},\,0\,<\,k\,\Rightarrow\,0\,<\,l\,\Rightarrow\,\mathrm{MehrdadThinRing}.\mathrm{coefficientMove}\,c\,k\,=\,\mathrm{MehrdadThinRing}.\mathrm{coefficientMove}\,c\,l\,\Rightarrow\,k\,=\,l$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.coefficientMove_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.coefficientMove_inj`.

**Theorem 1.17 (translate_box).**

$$\forall\,\{n\,:\,\mathbb{N}\}\,\{p\,u\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\,u\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,n\,0\,\Rightarrow\,p\,+\,u\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,n\,p$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.translate_box` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.translate_box`.

**Theorem 1.18 (hullNeighbors_lower_of_integralRepresentation).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{p\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\\mathrm{MehrdadThinRing}.\mathrm{IntegralRepresentation}\,n\,p\,\Rightarrow\\2\,\cdot\,n\,\cdot\,n\,+\,2\,\cdot\,n\,+\,1\,\leq\,(\mathrm{MehrdadThinRing}.\mathrm{hullNeighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,p).\mathrm{card}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.hullNeighbors_lower_of_integralRepresentation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.hullNeighbors_lower_of_integralRepresentation`.

**Theorem 1.19 (embed_injective).**

$$\mathrm{Function}.\mathrm{Injective}\,\mathrm{MehrdadThinRing}.\mathrm{embed}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.embed_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.embed_injective`.

**Theorem 1.20 (convexHull_endpointSum).**

$$\forall\,(n\,:\,\mathbb{N}),\,(\mathrm{convexHull}\,\mathbb{R})\,(\mathrm{MehrdadThinRing}.\mathrm{endpointSum}\,n)\,=\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.convexHull_endpointSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.convexHull_endpointSum`.

**Theorem 1.21 (vertex_integralRepresentation).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{z\,:\,\mathbb{R}\,\times\,\mathbb{R}\},\\z\,\in\,\mathrm{Set}.\mathrm{extremePoints}\,\mathbb{R}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,\Rightarrow\\\exists\,p,\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,p\,=\,z\,\land\,\mathrm{MehrdadThinRing}.\mathrm{IntegralRepresentation}\,n\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.vertex_integralRepresentation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.vertex_integralRepresentation`.

**Theorem 1.22 (opposite_involutive).**

$$\forall\,(p\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}),\,\mathrm{Function}.\mathrm{Involutive}\,(\mathrm{MehrdadThinRing}.\mathrm{opposite}\,p)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.opposite_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.opposite_involutive`.

**Theorem 1.23 (opposite_mem_box).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{p\,q\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,n\,p\,\Rightarrow\,\mathrm{MehrdadThinRing}.\mathrm{opposite}\,p\,q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,n\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.opposite_mem_box` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.opposite_mem_box`.

**Theorem 1.24 (extreme_opposite).**

$$\begin{aligned}\forall\,\{K\,:\,\mathrm{Set}\,(\mathbb{R}\,\times\,\mathbb{R})\}\,\{p\,q\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,p\,\in\,\mathrm{Set}.\mathrm{extremePoints}\,\mathbb{R}\,K\,\Rightarrow\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,q\,\in\,K\,\Rightarrow\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadThinRing}.\mathrm{opposite}\,p\,q)\,\in\,K\,\Rightarrow\,q\,=\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.extreme_opposite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.extreme_opposite`.

**Theorem 1.25 (extreme_hullNeighbors_upper).**

$$\begin{aligned}\forall\,\{K\,:\,\mathrm{Set}\,(\mathbb{R}\,\times\,\mathbb{R})\}\,\{n\,:\,\mathbb{N}\}\,\{p\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,p\,\in\,\mathrm{Set}.\mathrm{extremePoints}\,\mathbb{R}\,K\,\Rightarrow\,(\mathrm{MehrdadThinRing}.\mathrm{hullNeighbors}\,K\,n\,p).\mathrm{card}\,\leq\,2\,\cdot\,n\,\cdot\,n\,+\,2\,\cdot\,n\,+\,1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.extreme_hullNeighbors_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.extreme_hullNeighbors_upper`.

**Theorem 1.26 (extreme_neighbors_eq_hullNeighbors).**

$$\begin{aligned}\forall\,\{K\,:\,\mathrm{Set}\,(\mathbb{R}\,\times\,\mathbb{R})\}\,\{n\,:\,\mathbb{N}\}\,\{p\,:\,\mathrm{MehrdadThinRing}.\mathrm{LatticePoint}\},\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,p\,\in\,\mathrm{Set}.\mathrm{extremePoints}\,\mathbb{R}\,K\,\Rightarrow\\\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,K\,n\,p\,=\,\mathrm{MehrdadThinRing}.\mathrm{hullNeighbors}\,K\,n\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.extreme_neighbors_eq_hullNeighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadThinRing.extreme_neighbors_eq_hullNeighbors`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.box_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.coefficientMove_bounds`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.coefficientMove_inj`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.convexHull_endpointSum`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.decompose_halfOffset`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.embed_add`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.embed_injective`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.embed_sum`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.exists_lattice_vertex`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.extreme_hullNeighbors_upper`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.extreme_neighbors_eq_hullNeighbors`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.extreme_opposite`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.halfOffsets_card`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.hullNeighbors_lower_of_integralRepresentation`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.integralRepresentation_add_offset`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.integralRepresentation_mem_hull`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.mem_directions`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.mem_halfOffsets`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.opposite_involutive`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.opposite_mem_box`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.scaled_injective`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.scaled_mem_box`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.translate_box`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.vertex_counts`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.vertex_integralRepresentation`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/VertexCounts.vertex_mem_ring`
- Dependency: [D5/S3/Geometry/Polygons/MehrdadThinRing](../MehrdadThinRing.md)
