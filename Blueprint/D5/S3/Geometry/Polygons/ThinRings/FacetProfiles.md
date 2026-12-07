# Rounded zonotope profiles

## Abstract

Rounded zonotope profiles.

For each primitive upward direction d=(a,b) with |a|≤n and 1≤b≤n, its allowed height is b⌊n/max(|a|,b)⌋ and its cost is (a+b)/b. The total allowed height is W(n). At height y, allocate heights between zero and the respective capacities with sum y. The excess is the infimum of the cost-weighted differences from the allocation that fills exactly the directions with a+b<0. Write h(n)=2 corner(n)+n, where corner(n) is the height of that allocation. The left row profile is L(n,h,y)=h−y+⌈excess(n,y)⌉.

## Lean proof declarations

**Theorem 1.1 (mem_generators).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\iff\,-\mathrm{cast}\,n\,\leq\,d.1\,\land\,d.1\,\leq\,\mathrm{cast}\,n\,\land\,1\,\leq\,d.2\,\land\,d.2\,\leq\,n\,\land\,d.1.\mathrm{natAbs}.\mathrm{Coprime}\,d.2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.mem_generators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.mem_generators`.

**Theorem 1.2 (base_le_height).**

$$\forall\,(n\,:\,\mathbb{N})\,(d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}),\,\mathrm{MehrdadFacets}.\mathrm{base}\,n\,d\,\leq\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.base_le_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.base_le_height`.

**Theorem 1.3 (base_feasible).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,\mathrm{fun}\,d\,=>\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{base}\,n\,d)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.base_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.base_feasible`.

**Theorem 1.4 (feasible_nonempty).**

$$\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\},\,0\,\leq\,y\,\Rightarrow\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,(\mathrm{MehrdadFacets}.\mathrm{values}\,n\,y).\mathrm{Nonempty}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.feasible_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.feasible_nonempty`.

**Theorem 1.5 (cost_sign).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,<\,0\,\iff\,\mathrm{MehrdadFacets}.\mathrm{southwest}\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.cost_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.cost_sign`.

**Theorem 1.6 (objective_nonneg).**

$$\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\}\,\{w\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}\},\,\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w\,\Rightarrow\,0\,\leq\,\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,w$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.objective_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.objective_nonneg`.

**Theorem 1.7 (values_bddBelow).**

$$\forall\,(n\,:\,\mathbb{N})\,(y\,:\,\mathbb{R}),\,\mathrm{BddBelow}\,(\mathrm{MehrdadFacets}.\mathrm{values}\,n\,y)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.values_bddBelow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.values_bddBelow`.

**Theorem 1.8 (excess_nonneg).**

$$\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\},\,0\,\leq\,y\,\Rightarrow\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,0\,\leq\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,y$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.excess_nonneg`.

**Theorem 1.9 (excess_le).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\}\,\{w\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}\},\\\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,y\,\leq\,\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,w\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.excess_le`.

**Theorem 1.10 (corner_le_width).**

$$\forall\,(n\,:\,\mathbb{N}),\,\mathrm{MehrdadFacets}.\mathrm{corner}\,n\,\leq\,\mathrm{MehrdadFacets}.\mathrm{width}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.corner_le_width` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.corner_le_width`.

**Theorem 1.11 (excess_mono_from_corner).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{s\,t\,:\,\mathbb{R}\},\\\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,\leq\,s\,\Rightarrow\\s\,\leq\,t\,\Rightarrow\,t\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,s\,\leq\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,t\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_mono_from_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.excess_mono_from_corner`.

**Theorem 1.12 (steep_mem).**

$$\forall\,\{n\,m\,:\,\mathbb{N}\},\,2\,\leq\,m\,\Rightarrow\,m\,\leq\,n\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{steep}\,m\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.steep_mem`.

**Theorem 1.13 (steep_sw).**

$$\forall\,\{m\,:\,\mathbb{N}\},\,2\,\leq\,m\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{southwest}\,(\mathrm{MehrdadFacets}.\mathrm{steep}\,m)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_sw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.steep_sw`.

**Theorem 1.14 (steep_height).**

$$\forall\,\{n\,m\,:\,\mathbb{N}\},\,m\,\leq\,n\,\Rightarrow\,n\,<\,2\,\cdot\,m\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,(\mathrm{MehrdadFacets}.\mathrm{steep}\,m)\,=\,m\,-\,1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.steep_height`.

**Theorem 1.15 (steep_cost).**

$$\forall\,\{m\,:\,\mathbb{N}\},\,2\,\leq\,m\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{cost}\,(\mathrm{MehrdadFacets}.\mathrm{steep}\,m)\,=\,-1\,/\,\mathrm{cast}\,(m\,-\,1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.steep_cost`.

**Theorem 1.16 (steep_bound).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\2\,\leq\,n\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{southwest}\,d\,\Rightarrow\\\forall\,(j\,:\,\mathbb{N}),\\j\,=\,n\,-\,1\,\lor\,j\,=\,n\,-\,2\,\Rightarrow\,0\,<\,j\,\Rightarrow\,(j\,=\,n\,-\,2\,\Rightarrow\,d\,\neq\,\mathrm{MehrdadFacets}.\mathrm{steep}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,\leq\,-1\,/\,\mathrm{cast}\,j\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.steep_bound`.

**Theorem 1.17 (support_bound).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\}\,\{w\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}\},\\\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w\,\Rightarrow\\\forall\,m\,\leq\,0,\\\forall\,(b\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}),\\(\forall\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\\\mathrm{MehrdadFacets}.\mathrm{southwest}\,d\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,\leq\,m\,\lor\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,-\,m)\,\cdot\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d)\,\leq\,b\,d)\,\Rightarrow\\(\forall\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\,0\,\leq\,b\,d)\,\Rightarrow\\m\,\cdot\,(y\,-\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n))\,-\,\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\,b\,d\,\leq\,\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,w\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.support_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.support_bound`.

**Theorem 1.18 (allocations_below_corner).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{southwest}\,d\,\Rightarrow\\\forall\,\{q\,:\,\mathbb{R}\},\\0\,\leq\,q\,\Rightarrow\\q\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d)\,\Rightarrow\\(\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,\mathrm{fun}\,g\,=>\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{base}\,n\,g))\,\Rightarrow\\(\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,(y\,-\,q)\,\mathrm{fun}\,g\,=>\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{base}\,n\,g)\,-\,\mathrm{if}\,g\,=\,d\,\mathrm{then}\,q\,\mathrm{else}\,0)\,\land\\(\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,\mathrm{fun}\,g\,=>\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{base}\,n\,g)\,-\,\mathrm{if}\,g\,=\,d\,\mathrm{then}\,q\,\mathrm{else}\,0)\,=\\-(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,\cdot\,q)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.allocations_below_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.allocations_below_corner`.

**Theorem 1.19 (first_support).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{R}\},\\0\,\leq\,y\,\Rightarrow\,y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,-\,y)\,/\,\mathrm{cast}\,(n\,-\,1)\,\leq\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.first_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.first_support`.

**Theorem 1.20 (excess_first_edge).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\,\forall\,\{q\,:\,\mathbb{R}\},\,0\,\leq\,q\,\Rightarrow\,q\,\leq\,\mathrm{cast}\,(n\,-\,1)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,-\,q)\,=\,q\,/\,\mathrm{cast}\,(n\,-\,1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_first_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.excess_first_edge`.

**Theorem 1.21 (second_support).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{R}\},\\0\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\1\,+\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,-\,\mathrm{cast}\,(n\,-\,1)\,-\,y)\,/\,\mathrm{cast}\,(n\,-\,2)\,\leq\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.second_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.second_support`.

**Theorem 1.22 (excess_second_edge).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{q\,:\,\mathbb{R}\},\\0\,\leq\,q\,\Rightarrow\,q\,\leq\,\mathrm{cast}\,(n\,-\,2)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,-\,\mathrm{cast}\,(n\,-\,1)\,-\,q)\,=\,1\,+\,q\,/\,\mathrm{cast}\,(n\,-\,2)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_second_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.excess_second_edge`.

**Theorem 1.23 (row_slope).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,(h\,s\,t\,:\,\mathbb{Z}),\\\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,-\,\mathrm{cast}\,(n\,-\,1)\,\leq\,s\,\Rightarrow\\s\,\leq\,t\,\Rightarrow\,t\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,s\,-\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,t\,\leq\,t\,-\,s\,+\,1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.row_slope`.

**Theorem 1.24 (mirror_mem).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{mirror}\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.mirror_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.mirror_mem`.

**Theorem 1.25 (mirror_height).**

$$\forall\,(n\,:\,\mathbb{N})\,(d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}),\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,(\mathrm{MehrdadFacets}.\mathrm{mirror}\,d)\,=\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.mirror_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.mirror_height`.

**Theorem 1.26 (sum_mirror_real).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(f\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}),\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\,f\,(\mathrm{MehrdadFacets}.\mathrm{mirror}\,d)\,=\,\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\,f\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.sum_mirror_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.sum_mirror_real`.

**Theorem 1.27 (mirror_cost).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{cost}\,(\mathrm{MehrdadFacets}.\mathrm{mirror}\,d)\,-\,1\,=\,-(\mathrm{MehrdadFacets}.\mathrm{cost}\,d\,-\,1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.mirror_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.mirror_cost`.

**Theorem 1.28 (objective_reflect).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\}\,\{w\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\,\Rightarrow\,\mathbb{R}\},\\\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,y\,w\,\Rightarrow\\\exists\,u,\\\mathrm{MehrdadFacets}.\mathrm{Feasible}\,n\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,y)\,u\,\land\\\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,u\,-\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,y)\,=\,\mathrm{MehrdadFacets}.\mathrm{objective}\,n\,w\,-\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.objective_reflect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.objective_reflect`.

**Theorem 1.29 (excess_reflect_le).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{y\,:\,\mathbb{R}\},\\0\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,y)\,-\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,y)\,\leq\\\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,y\,-\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_reflect_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.excess_reflect_le`.

**Theorem 1.30 (row_reflect).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,(h\,y\,:\,\mathbb{Z}),\\0\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,(\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,-\,y)\,=\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_reflect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.row_reflect`.

**Theorem 1.31 (sum_negative_eq_positive).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N}),\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{negative}\,n,\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d\,=\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{positive}\,n,\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.sum_negative_eq_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.sum_negative_eq_positive`.

**Theorem 1.32 (width_partition).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N}),\\\mathrm{MehrdadFacets}.\mathrm{width}\,n\,=\\2\,\cdot\,\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{negative}\,n,\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d\,+\\\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{vertical}\,n,\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.width_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.width_partition`.

**Theorem 1.33 (sum_sw).**

$$\forall\,(n\,:\,\mathbb{N}),\,\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{downwardToDiagonal}\,n,\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d\,=\,\mathrm{MehrdadFacets}.\mathrm{corner}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.sum_sw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.sum_sw`.

**Theorem 1.34 (diagonalAndShallow_mem).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{diagonalAndShallow}\,n\,\Rightarrow\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{negative}\,n\,\land\,\neg\mathrm{MehrdadFacets}.\mathrm{southwest}\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.diagonalAndShallow_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.diagonalAndShallow_mem`.

**Theorem 1.35 (sum_diagonalAndShallow).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,7\,\leq\,n\,\Rightarrow\,\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{diagonalAndShallow}\,n,\,\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d\,=\,n\,+\,2\,\cdot\,n\,+\,2\,\cdot\,(n\,-\,1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.sum_diagonalAndShallow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.sum_diagonalAndShallow`.

**Theorem 1.36 (midpoint_gap).**

$$\forall\,\{n\,:\,\mathbb{N}\},\,7\,\leq\,n\,\Rightarrow\,2\,\cdot\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n\,+\,n)\,+\,(9\,\cdot\,n\,-\,4)\,\leq\,\mathrm{MehrdadFacets}.\mathrm{width}\,n$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.midpoint_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.midpoint_gap`.

**Theorem 1.37 (half_width_available).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N}),\\\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\leq\,2\,\cdot\,\sum\,d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n,\,\mathrm{if}\,d.1\,\leq\,0\,\mathrm{then}\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{height}\,n\,d)\,\mathrm{else}\,0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.half_width_available` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.half_width_available`.

**Theorem 1.38 (left_antitone).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{s\,t\,:\,\mathbb{R}\},\\0\,\leq\,s\,\Rightarrow\,s\,\leq\,t\,\Rightarrow\,2\,\cdot\,t\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,t\,-\,t\,\leq\,\mathrm{MehrdadFacets}.\mathrm{excess}\,n\,s\,-\,s\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.left_antitone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.left_antitone`.

**Theorem 1.39 (row_antitone).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,(h\,:\,\mathbb{Z})\,\{s\,t\,:\,\mathbb{Z}\},\\0\,\leq\,s\,\Rightarrow\,s\,\leq\,t\,\Rightarrow\,2\,\cdot\,t\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,t\,\leq\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,s\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_antitone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.row_antitone`.

**Theorem 1.40 (row_below_diagonal).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,(h\,y\,:\,\mathbb{Z}),\\\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,-\,\mathrm{cast}\,(n\,-\,1)\,\leq\,y\,\Rightarrow\,y\,<\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,y\,=\,h\,-\,y\,+\,1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_below_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.row_below_diagonal`.

**Theorem 1.41 (row_two_edges_below).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\7\,\leq\,n\,\Rightarrow\\\forall\,(h\,y\,:\,\mathbb{Z}),\\\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,-\,\mathrm{cast}\,(n\,-\,1)\,-\,\mathrm{cast}\,(n\,-\,2)\,\leq\,y\,\Rightarrow\\y\,<\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{corner}\,n)\,-\,\mathrm{cast}\,(n\,-\,1)\,\Rightarrow\,\mathrm{MehrdadFacets}.\mathrm{row}\,n\,h\,y\,=\,h\,-\,y\,+\,2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_two_edges_below` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadFacets.row_two_edges_below`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.allocations_below_corner`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.base_feasible`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.base_le_height`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.corner_le_width`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.cost_sign`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.diagonalAndShallow_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_first_edge`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_le`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_mono_from_corner`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_nonneg`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_reflect_le`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.excess_second_edge`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.feasible_nonempty`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.first_support`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.half_width_available`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.left_antitone`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.mem_generators`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.midpoint_gap`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.mirror_cost`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.mirror_height`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.mirror_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.objective_nonneg`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.objective_reflect`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_antitone`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_below_diagonal`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_reflect`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_slope`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.row_two_edges_below`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.second_support`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_bound`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_cost`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_height`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.steep_sw`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.sum_diagonalAndShallow`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.sum_mirror_real`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.sum_negative_eq_positive`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.sum_sw`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.support_bound`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.values_bddBelow`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/FacetProfiles.width_partition`
