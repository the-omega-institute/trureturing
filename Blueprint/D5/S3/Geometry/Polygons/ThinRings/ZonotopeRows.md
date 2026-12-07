# Real and lattice rows of the zonotope

## Abstract

Real and lattice rows of the zonotope.

Let H_n be the normalized real Minkowski sum of the scaled primitive segments. On each real row y between 0 and W(n), the feasible allocations give the left endpoint h(n)−y+excess(n,y) and horizontal reflection gives the right endpoint. Write L_n(y)=h(n)−y+⌈excess(n,y)⌉ at integer y. A lattice site on that row belongs to H_n exactly when its first coordinate lies in [L_n(y),W(n)−L_n(y)]. For n≥7, the sector separation inequalities instantiate the full row Slice used in the conditional row theorem.

**Theorem 1.1 (Coordinate exchange preserves hull membership).**

$$\forall n \in \mathbb{N},\; \forall x \in \mathbb{R},\; \forall y \in \mathbb{R},\; (((y,x) \in \operatorname{H}\left(n\right)) \iff ((x,y) \in \operatorname{H}\left(n\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.hull_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Swapping coordinates permutes the primitive generators up to sign. The normalized segments absorb this sign choice, so their Minkowski sum is invariant under coordinate exchange.

## Lean proof declarations

**Theorem 1.2 (embed_add).**

$$\begin{aligned}\forall\,(u\,v\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(u\,+\,v)\,=\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,u\,+\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,v\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.embed_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.embed_add`.

**Theorem 1.3 (embed_sum).**

$$\begin{aligned}\forall\,\{\iota\,:\,\mathrm{Type}\,u_{1}\}\,(s\,:\,\mathrm{Finset}\,\iota)\,(v\,:\,\iota\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\sum\,i\,\in\,s,\,v\,i)\,=\,\sum\,i\,\in\,s,\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,(v\,i)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.embed_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.embed_sum`.

**Theorem 1.4 (normalSegment_eq_translate).**

$$\begin{aligned}\forall\,(v\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,v\,=\\\{\mathrm{MehrdadThinRing}.\mathrm{embed}\,(-\mathrm{MehrdadZonotopeRows}.\mathrm{mins}\,v)\}\,+\,\mathrm{segment}\,\mathbb{R}\,0\,(\mathrm{MehrdadThinRing}.\mathrm{embed}\,v)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.normalSegment_eq_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.normalSegment_eq_translate`.

**Theorem 1.5 (hull_eq_sum_normal).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N}),\\\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,=\\\sum\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.hull_eq_sum_normal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.hull_eq_sum_normal`.

**Theorem 1.6 (mins_neg).**

$$\forall\,(v\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\,\mathrm{MehrdadZonotopeRows}.\mathrm{mins}\,(-v)\,=\,\mathrm{MehrdadZonotopeRows}.\mathrm{mins}\,v\,-\,v$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mins_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mins_neg`.

**Theorem 1.7 (normalSegment_neg).**

$$\forall\,(v\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\,\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,(-v)\,=\,\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,v$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.normalSegment_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.normalSegment_neg`.

**Theorem 1.8 (edge_neg).**

$$\forall\,(n\,:\,\mathbb{N})\,(d\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\,\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(-d)\,=\,-\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,d$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.edge_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.edge_neg`.

**Theorem 1.9 (mem_directions).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\iff\\0\,\leq\,d.1\,\land\,d.1\,\leq\,\mathrm{cast}\,n\,\land\,-\mathrm{cast}\,n\,\leq\,d.2\,\land\,d.2\,\leq\,\mathrm{cast}\,n\,\land\,(0\,<\,d.1\,\lor\,0\,<\,d.2)\,\land\,d.1.\mathrm{natAbs}.\mathrm{Coprime}\,d.2.\mathrm{natAbs}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_directions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mem_directions`.

**Theorem 1.10 (mem_liftUp).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}\},\\d\,\in\,\mathrm{Finset}.\mathrm{map}\,\mathrm{MehrdadZonotopeRows}.\mathrm{liftUp}\,(\mathrm{MehrdadFacets}.\mathrm{generators}\,n)\,\iff\\-\mathrm{cast}\,n\,\leq\,d.1\,\land\,d.1\,\leq\,\mathrm{cast}\,n\,\land\,0\,<\,d.2\,\land\,d.2\,\leq\,\mathrm{cast}\,n\,\land\,d.1.\mathrm{natAbs}.\mathrm{Coprime}\,d.2.\mathrm{natAbs}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_liftUp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mem_liftUp`.

**Theorem 1.11 (horizontal_of_zero).**

$$\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}\},\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\,d.2\,=\,0\,\Rightarrow\,d\,=\,(1,\,0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.horizontal_of_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.horizontal_of_zero`.

**Theorem 1.12 (sum_upward).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N}),\\1\,\leq\,n\,\Rightarrow\\\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,=\\\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(1,\,0))\,+\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\\\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(\mathrm{MehrdadZonotopeRows}.\mathrm{liftUp}\,d))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.sum_upward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.sum_upward`.

**Theorem 1.13 (edge_horizontal).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(1,\,0))\,=\,\{p\,|\,p.1\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,n\,\land\,p.2\,=\,0\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.edge_horizontal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.edge_horizontal`.

**Theorem 1.14 (edge_coordinates).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N}),\\\forall\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\\(\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(\mathrm{MehrdadZonotopeRows}.\mathrm{liftUp}\,d))).2\,=\\\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d)\,\land\\(\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(\mathrm{MehrdadZonotopeRows}.\mathrm{liftUp}\,d))).1\,=\\(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,-\,1)\,\cdot\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.edge_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.edge_coordinates`.

**Theorem 1.15 (segment_coordinate).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\\forall\,(p\,:\,\mathbb{R}\,\times\,\mathbb{R}),\\p\,\in\,\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(\mathrm{MehrdadZonotopeRows}.\mathrm{liftUp}\,d))\,\iff\\p.2\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d)\,\land\\p.1\,=\\-\mathrm{min}\,0\,(\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(\mathrm{MehrdadZonotopeRows}.\mathrm{liftUp}\,d))).1\,+\\(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,-\,1)\,\cdot\,p.2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.segment_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.segment_coordinate`.

**Theorem 1.16 (horizontal_sum).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\}\,\{w\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}\},\\\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w\,\Rightarrow\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\\(-\mathrm{min}\,0\,(\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(\mathrm{MehrdadZonotopeRows}.\mathrm{liftUp}\,d))).1\,+\\(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,-\,1)\,\cdot\,w\,d)\,=\\\mathrm{MehrdadZonotopeRows}.\mathrm{supportLevel}\,n\,-\,y\,+\,\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,w\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.horizontal_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.horizontal_sum`.

**Theorem 1.17 (mem_hull_iff_allocation).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,(x\,y\,:\,\mathbb{R}),\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\iff\\\exists\,w,\\\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w\,\land\\\exists\,t\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,n,\,x\,=\,\mathrm{MehrdadZonotopeRows}.\mathrm{supportLevel}\,n\,-\,y\,+\,\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,w\,+\,t\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_hull_iff_allocation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mem_hull_iff_allocation`.

**Theorem 1.18 (feasible_bounds).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\}\,\{w\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}\},\\\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w\,\Rightarrow\,0\,\leq\,y\,\land\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.feasible_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.feasible_bounds`.

**Theorem 1.19 (feasible_exists).**

$$\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\},\,0\,\leq\,y\,\Rightarrow\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,\exists\,w,\,\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.feasible_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.feasible_exists`.

**Theorem 1.20 (exists_hull_on_row_iff).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,1\,\leq\,n\,\Rightarrow\,\forall\,(y\,:\,\mathbb{R}),\,(\exists\,x,\,(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,\iff\,y\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.exists_hull_on_row_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.exists_hull_on_row_iff`.

**Theorem 1.21 (convex_hull_rows).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{Convex}\,\mathbb{R}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.convex_hull_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.convex_hull_rows`.

**Theorem 1.22 (compact_hull_rows).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{IsCompact}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.compact_hull_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.compact_hull_rows`.

**Theorem 1.23 (min_hull_row).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{R}\},\\y\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\exists\,x,\,(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\land\,\forall\,(u\,:\,\mathbb{R}),\,(u,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\,x\,\leq\,u\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.min_hull_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.min_hull_row`.

**Theorem 1.24 (left_boundary).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{R}\},\\y\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\mathrm{have}\,x\,:=\,\mathrm{MehrdadZonotopeRows}.\mathrm{supportLevel}\,n\,-\,y\,+\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,y;\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\land\,\forall\,(u\,:\,\mathbb{R}),\,(u,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\,x\,\leq\,u\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.left_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.left_boundary`.

**Theorem 1.25 (swapDirection_mem).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{swapDirection}\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.swapDirection_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.swapDirection_mem`.

**Theorem 1.26 (swapDirection_twice).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{swapDirection}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{swapDirection}\,d)\,=\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.swapDirection_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.swapDirection_twice`.

**Theorem 1.27 (edge_swap).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(d\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,(\mathrm{Prod}.\mathrm{swap}\,d)\,=\,\mathrm{Prod}.\mathrm{swap}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{edge}\,n\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.edge_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.edge_swap`.

**Theorem 1.28 (normalSegment_swap).**

$$\begin{aligned}\forall\,(v\,:\,\mathrm{MehrdadZonotopeRows}.\mathrm{Lattice}),\\\mathrm{coe}\,(\mathrm{LinearEquiv}.\mathrm{prodComm}\,\mathbb{R}\,\mathbb{R}\,\mathbb{R})\,''\,\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,v\,=\\\mathrm{MehrdadZonotopeRows}.\mathrm{normalSegment}\,(\mathrm{Prod}.\mathrm{swap}\,v)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.normalSegment_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.normalSegment_swap`.

**Theorem 1.29 (allocation_term_nonneg).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\\forall\,\{w\,:\,\mathbb{R}\},\,w\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d)\,\Rightarrow\,0\,\leq\,\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,\cdot\,(w\,-\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{base}\,n\,d))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.allocation_term_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.allocation_term_nonneg`.

**Theorem 1.30 (support_le).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,1\,\leq\,n\,\Rightarrow\,\forall\,\{x\,y\,:\,\mathbb{R}\},\,(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{supportLevel}\,n\,\leq\,x\,+\,y$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.support_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.support_le`.

**Theorem 1.31 (diagonal_mem).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,1\,\leq\,n\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{diagonal}\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.diagonal_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.diagonal_mem`.

**Theorem 1.32 (tangent_iff).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,=\,0\,\iff\,d\,=\,\mathrm{MehrdadZonotopeRows}.\mathrm{diagonal})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.tangent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.tangent_iff`.

**Theorem 1.33 (diagonal_height).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,\mathrm{MehrdadZonotopeRows}.\mathrm{diagonal}\,=\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.diagonal_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.diagonal_height`.

**Theorem 1.34 (diagonal_base).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{MehrdadFacets}.\mathrm{base}\,n\,\mathrm{MehrdadZonotopeRows}.\mathrm{diagonal}\,=\,0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.diagonal_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.diagonal_base`.

**Theorem 1.35 (mem_southwest_facet_iff).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{R}\},\\(\mathrm{MehrdadZonotopeRows}.\mathrm{supportLevel}\,n\,-\,y,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\iff\\y\,\in\,\mathrm{Set}.\mathrm{Icc}\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n))\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,+\,\mathrm{cast}\,n)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_southwest_facet_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mem_southwest_facet_iff`.

**Theorem 1.36 (supportLevel_eq).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,1\,\leq\,n\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{supportLevel}\,n\,=\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.supportLevel_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.supportLevel_eq`.

**Theorem 1.37 (mirror_mem).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{mirror}\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mirror_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mirror_mem`.

**Theorem 1.38 (mirror_sum).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(f\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}),\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\,f\,(\mathrm{MehrdadZonotopeRows}.\mathrm{mirror}\,d)\,=\,\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\,f\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mirror_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mirror_sum`.

**Theorem 1.39 (mirror_slope).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{cost}\,(\mathrm{MehrdadZonotopeRows}.\mathrm{mirror}\,d)\,-\,1\,=\,-(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,-\,1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mirror_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mirror_slope`.

**Theorem 1.40 (horizontal_allocation_reflect).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\}\,\{w\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}\},\\\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w\,\Rightarrow\\(\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,\mathrm{fun}\,d\,=>\,w\,(\mathrm{MehrdadZonotopeRows}.\mathrm{mirror}\,d))\,\land\\(\mathrm{MehrdadZonotopeRows}.\mathrm{supportLevel}\,n\,-\,y\,+\\\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,\mathrm{fun}\,d\,=>\,w\,(\mathrm{MehrdadZonotopeRows}.\mathrm{mirror}\,d))\,=\\2\,\cdot\,\mathrm{MehrdadZonotopeRows}.\mathrm{leftShift}\,n\,-\,(\mathrm{MehrdadZonotopeRows}.\mathrm{supportLevel}\,n\,-\,y\,+\,\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,w)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.horizontal_allocation_reflect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.horizontal_allocation_reflect`.

**Theorem 1.41 (hull_horizontal_reflect).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{x\,y\,:\,\mathbb{R}\},\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\,(\mathrm{MehrdadZonotopeRows}.\mathrm{horizontalWidth}\,n\,-\,x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.hull_horizontal_reflect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.hull_horizontal_reflect`.

**Theorem 1.42 (horizontalWidth_eq).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,1\,\leq\,n\,\Rightarrow\,\mathrm{MehrdadZonotopeRows}.\mathrm{horizontalWidth}\,n\,=\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.horizontalWidth_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.horizontalWidth_eq`.

**Theorem 1.43 (hull_reflect_x).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\,\forall\,\{x\,y\,:\,\mathbb{R}\},\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\iff\,(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.hull_reflect_x` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.hull_reflect_x`.

**Theorem 1.44 (mem_hull_real_row).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{x\,y\,:\,\mathbb{R}\},\\y\,\in\,\mathrm{Set}.\mathrm{Icc}\,0\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\mathrm{have}\,l\,:=\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,-\,y\,+\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,y;\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\iff\,l\,\leq\,x\,\land\,x\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,l\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_hull_real_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mem_hull_real_row`.

**Theorem 1.45 (mem_hull_lattice_row).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{x\,y\,:\,\mathbb{Z}\},\\0\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\mathrm{have}\,L\,:=\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,y;\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\iff\,L\,\leq\,x\,\land\,x\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,L\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_hull_lattice_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.mem_hull_lattice_row`.

**Theorem 1.46 (diagonal_support).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\,\forall\,\{x\,y\,:\,\mathbb{Z}\},\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n\,\leq\,x\,+\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.diagonal_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.diagonal_support`.

**Theorem 1.47 (sector_slice).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{Z}\},\\\mathrm{MehrdadFacets}.\mathrm{sectorStart}\,n\,\leq\,y\,\Rightarrow\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\mathrm{MehrdadThinRing}.\mathrm{Slice}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n))\,y\\(\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.sector_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.sector_slice`.

**Theorem 1.48 (sector_core_of_left_count).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{x\,y\,:\,\mathbb{Z}\},\\x\,\leq\,y\,\Rightarrow\\2\,\cdot\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\(x,\,y)\,\in\,\mathrm{MehrdadThinRing}.\mathrm{ring}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,\Rightarrow\\2\,\cdot\,n\,\cdot\,n\,+\,2\,\cdot\,n\,+\,1\,\leq\\(\mathrm{MehrdadThinRing}.\mathrm{hullNeighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\\(\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,y,\,y)).\mathrm{card}\,\Rightarrow\\2\,\cdot\,n\,\cdot\,n\,+\,2\,\cdot\,n\,+\,1\,\leq\,(\mathrm{MehrdadThinRing}.\mathrm{neighbors}\,(\mathrm{MehrdadThinRing}.\mathrm{hull}\,n)\,n\,(x,\,y)).\mathrm{card}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.sector_core_of_left_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadZonotopeRows.sector_core_of_left_count`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.allocation_term_nonneg`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.compact_hull_rows`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.convex_hull_rows`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.diagonal_base`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.diagonal_height`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.diagonal_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.diagonal_support`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.edge_coordinates`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.edge_horizontal`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.edge_neg`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.edge_swap`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.embed_add`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.embed_sum`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.exists_hull_on_row_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.feasible_bounds`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.feasible_exists`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.horizontalWidth_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.horizontal_allocation_reflect`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.horizontal_of_zero`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.horizontal_sum`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.hull_eq_sum_normal`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.hull_horizontal_reflect`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.hull_reflect_x`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.hull_swap`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.left_boundary`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_directions`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_hull_iff_allocation`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_hull_lattice_row`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_hull_real_row`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_liftUp`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mem_southwest_facet_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.min_hull_row`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mins_neg`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mirror_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mirror_slope`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.mirror_sum`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.normalSegment_eq_translate`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.normalSegment_neg`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.normalSegment_swap`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.sector_core_of_left_count`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.sector_slice`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.segment_coordinate`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.sum_upward`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.supportLevel_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.support_le`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.swapDirection_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.swapDirection_twice`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows.tangent_iff`
- Dependency: [D5/S3/Geometry/Polygons/MehrdadThinRing](../MehrdadThinRing.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/FacetProfiles](FacetProfiles.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/SectorSeparation](SectorSeparation.md)
