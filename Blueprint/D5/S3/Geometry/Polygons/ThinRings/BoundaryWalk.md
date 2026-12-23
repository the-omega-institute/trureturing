# Supporting lines of the zonotope

## Abstract

Supporting lines of the zonotope.

Increasing values of the cost c=(a+b)/b order the upward generators along the left boundary. Write Y(n,c) for the sum of the heights of directions with cost less than c, and X(n,c) for the abscissa attained by filling those directions. The supporting line is x=X(n,c)+(c−1)(y−Y(n,c)). Its active edge closes at the sum of heights of directions with cost at most c. Reflection supplies the opposite supporting line. Strict inequalities in the two supports of each edge and in 0<y<W(n) describe the interior.

**Theorem 1.1 (The real hull has nonempty interior).**

$$\forall n \in \mathbb{N},\; ((1 \leq n) \implies \operatorname{Nonempty}\left(\operatorname{interior}\left(\operatorname{H}\left(n\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.hull_interior_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the middle row the horizontal generator gives two feasible sites a positive distance apart. Their midpoint satisfies every supporting inequality strictly.

## Lean proof declarations

**Theorem 1.2 (sum_prefix).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(c\,:\,\mathbb{R}),\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\,\mathrm{MehrdadZonotopeRows}.\mathrm{prefixAllocation}\,n\,c\,d\,=\,\mathrm{MehrdadZonotopeRows}.\mathrm{prefixHeight}\,n\,c\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.sum_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.sum_prefix`.

**Theorem 1.3 (sum_slope).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(c\,:\,\mathbb{R}),\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\mathrm{with}\,\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,=\,c,\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d)\,=\\\mathrm{MehrdadZonotopeRows}.\mathrm{throughHeight}\,n\,c\,-\,\mathrm{MehrdadZonotopeRows}.\mathrm{prefixHeight}\,n\,c\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.sum_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.sum_slope`.

**Theorem 1.4 (left_walk_edge).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{c\,y\,:\,\mathbb{R}\},\\\mathrm{MehrdadZonotopeRows}.\mathrm{prefixHeight}\,n\,c\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{MehrdadZonotopeRows}.\mathrm{throughHeight}\,n\,c\,\Rightarrow\\\mathrm{have}\,x\,:=\,\mathrm{MehrdadZonotopeRows}.\mathrm{prefixX}\,n\,c\,+\,(c\,-\,1)\,\cdot\,(y\,-\,\mathrm{MehrdadZonotopeRows}.\mathrm{prefixHeight}\,n\,c);\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\land\,\forall\,(u\,:\,\mathbb{R}),\,(u,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\,x\,\leq\,u\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.left_walk_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.left_walk_edge`.

**Theorem 1.5 (left_walk_covers).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{R}\},\\0\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\exists\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\\\mathrm{MehrdadZonotopeRows}.\mathrm{prefixHeight}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,\leq\,y\,\land\\y\,\leq\,\mathrm{MehrdadZonotopeRows}.\mathrm{throughHeight}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.left_walk_covers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.left_walk_covers`.

**Theorem 1.6 (left_walk_support).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,(c\,:\,\mathbb{R})\,\{x\,y\,:\,\mathbb{R}\},\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\\\mathrm{MehrdadZonotopeRows}.\mathrm{prefixX}\,n\,c\,+\,(c\,-\,1)\,\cdot\,(y\,-\,\mathrm{MehrdadZonotopeRows}.\mathrm{prefixHeight}\,n\,c)\,\leq\,x\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.left_walk_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.left_walk_support`.

**Theorem 1.7 (mem_hull_iff_walk_halfplanes).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,(x\,y\,:\,\mathbb{R}),\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\iff\\y\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\land\\\forall\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\\\mathrm{MehrdadZonotopeRows}.\mathrm{walkLine}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,y\,\leq\,x\,\land\\x\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,\mathrm{MehrdadZonotopeRows}.\mathrm{walkLine}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.mem_hull_iff_walk_halfplanes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mem_hull_iff_walk_halfplanes`.

**Theorem 1.8 (walkLine_continuous).**

$$\forall\,(n\,:\,\mathbb{N})\,(c\,:\,\mathbb{R}),\,\mathrm{Continuous}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{walkLine}\,n\,c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.walkLine_continuous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.walkLine_continuous`.

**Theorem 1.9 (isOpen_strictWalk).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{IsOpen}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{strictWalk}\,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.isOpen_strictWalk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.isOpen_strictWalk`.

**Theorem 1.10 (strictWalk_subset).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,1\,\leq\,n\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{strictWalk}\,n\,\subseteq\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.strictWalk_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.strictWalk_subset`.

**Theorem 1.11 (interior_fst_room).**

$$\forall\,\{K\,:\,\mathrm{Set}\,(\mathbb{R}\,\times\,\mathbb{R})\}\,\{x\,y\,:\,\mathbb{R}\},\,(x,\,y)\,\in\,\mathrm{interior}\,K\,\Rightarrow\,\exists\,\varepsilon\,>\,0,\,(x\,-\,\varepsilon,\,y)\,\in\,K\,\land\,(x\,+\,\varepsilon,\,y)\,\in\,K$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.interior_fst_room` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.interior_fst_room`.

**Theorem 1.12 (interior_eq_strictWalk).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,1\,\leq\,n\,\Rightarrow\,\mathrm{interior}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,=\,\mathrm{MehrdadZonotopeRows}.\mathrm{strictWalk}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.interior_eq_strictWalk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.interior_eq_strictWalk`.

**Theorem 1.13 (box_mem).**

$$\begin{aligned}\forall\,\{r\,:\,\mathbb{N}\}\,\{p\,q\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}\},\\q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,r\,p\,\iff\,(p.1\,-\,\mathrm{cast}\,r\,\leq\,q.1\,\land\,q.1\,\leq\,p.1\,+\,\mathrm{cast}\,r)\,\land\,p.2\,-\,\mathrm{cast}\,r\,\leq\,q.2\,\land\,q.2\,\leq\,p.2\,+\,\mathrm{cast}\,r\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.box_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.box_mem`.

**Theorem 1.14 (ring_transport).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,(f\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}\,\equiv\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\(\forall\,(r\,:\,\mathbb{N})\,(p\,q\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\,f\,q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,r\,(f\,p)\,\iff\,q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{box}\,r\,p)\,\Rightarrow\\(\forall\,(q\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(f\,q)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\iff\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,q\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,\Rightarrow\\\forall\,(p\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\(f\,p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\iff\,p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n)\,\land\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,(f\,p)).\mathrm{card}\,=\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,p).\mathrm{card}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.ring_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.ring_transport`.

**Theorem 1.15 (swap_transport).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,(p\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\(\mathrm{Prod}.\mathrm{swap}\,p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\iff\\p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n)\,\land\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,(\mathrm{Prod}.\mathrm{swap}\,p)).\mathrm{card}\,=\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,p).\mathrm{card}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.swap_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.swap_transport`.

**Theorem 1.16 (reflectX_transport).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,(p\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\\mathrm{have}\,W\,:=\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n);\\((W\,-\,p.1,\,p.2)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\iff\\p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n)\,\land\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,(W\,-\,p.1,\,p.2)).\mathrm{card}\,=\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,p).\mathrm{card}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.reflectX_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.reflectX_transport`.

**Theorem 1.17 (reflectY_transport).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,(p\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\\mathrm{have}\,W\,:=\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n);\\((p.1,\,W\,-\,p.2)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\iff\\p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n)\,\land\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,(p.1,\,W\,-\,p.2)).\mathrm{card}\,=\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,p).\mathrm{card}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.reflectY_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.reflectY_transport`.

**Theorem 1.18 (sector_representative).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{p\,:\,\mathbb{Z}\,\times\,\mathbb{Z}\},\\p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\Rightarrow\\\exists\,x\,y,\\x\,\leq\,y\,\land\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\land\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\land\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,(x,\,y)).\mathrm{card}\,=\\(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,p).\mathrm{card}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.sector_representative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.sector_representative`.

**Theorem 1.19 (core_of_left_counts).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\(\forall\,(y\,:\,\mathbb{Z}),\\\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,\leq\,y\,\Rightarrow\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\2\,\cdot\,n\,\cdot\,n\,+\,2\,\cdot\,n\,+\,1\,\leq\\(\mathrm{MehrdadThinRing}.\mathrm{hullNeighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\\(\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,y,\,y)).\mathrm{card})\,\Rightarrow\\\forall\,\{p\,:\,\mathbb{Z}\,\times\,\mathbb{Z}\},\\p\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\Rightarrow\\2\,\cdot\,n\,\cdot\,n\,+\,2\,\cdot\,n\,+\,1\,\leq\,(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,p).\mathrm{card}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.core_of_left_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.core_of_left_counts`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.box_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.core_of_left_counts`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.hull_interior_nonempty`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.interior_eq_strictWalk`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.interior_fst_room`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.isOpen_strictWalk`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.left_walk_covers`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.left_walk_edge`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.left_walk_support`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.mem_hull_iff_walk_halfplanes`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.reflectX_transport`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.reflectY_transport`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.ring_transport`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.sector_representative`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.strictWalk_subset`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.sum_prefix`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.sum_slope`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.swap_transport`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk.walkLine_continuous`
- Dependency: [D5/S3/Geometry/Polygons/MehrdadThinRing](../MehrdadThinRing.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/FacetProfiles](FacetProfiles.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/SectorSeparation](SectorSeparation.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows](ZonotopeRows.md)
