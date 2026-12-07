# Integer row clipping and exact neighbor counts

## Abstract

Integer row clipping and exact neighbor counts.

For an integer halfplane ax+by≤c, the radius-k erosion replaces c by c−k(|a|+|b|). On row y put r=c−k(|a|+|b|)−by. A positive a gives the inclusive upper bound ⌊r/a⌋, a negative a gives the inclusive lower bound −⌊r/(−a)⌋, and a=0 either leaves the row intact or makes it empty. Starting with [0,w], clip at every halfplane to obtain the outer interval at k=0 and the inner interval at k=n+1. For each row intersect both intervals with [x−n,x+n] and subtract the inner length from the outer length. Summing over y−n through y+n gives the closed shell count. The checker verifies it is at least Q(n)=2n²+2n+1 at every outer site that lies outside the inner interval.

## Lean proof declarations

### MehrdadSixBases.Halfplane.mk.inj

$$
\forall\,\{a\,b\,c\,a_{1}\,b_{1}\,c_{1}\,:\,\mathbb{Z}\},\,\{\,a\,:=\,a,\,b\,:=\,b,\,c\,:=\,c\,\}\,=\,\{\,a\,:=\,a_{1},\,b\,:=\,b_{1},\,c\,:=\,c_{1}\,\}\,\Rightarrow\,a\,=\,a_{1}\,\land\,b\,=\,b_{1}\,\land\,c\,=\,c_{1}
$$

### MehrdadSixBases.Halfplane.mk.injEq

$$
\begin{aligned}\forall\,(a\,b\,c\,a_{1}\,b_{1}\,c_{1}\,:\,\mathbb{Z}),\\(\{\,a\,:=\,a,\,b\,:=\,b,\,c\,:=\,c\,\}\,=\,\{\,a\,:=\,a_{1},\,b\,:=\,b_{1},\,c\,:=\,c_{1}\,\})\,=\,(a\,=\,a_{1}\,\land\,b\,=\,b_{1}\,\land\,c\,=\,c_{1})\end{aligned}
$$

**Theorem 1.1 (mem_points).**

$$\forall\,(i\,:\,\mathrm{MehrdadSixBases}.\mathrm{Interval})\,(x\,:\,\mathbb{Z}),\,x\,\in\,\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{points}\,i\,\iff\,\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,i\,x$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.mem_points` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.Interval.mem_points`.

**Theorem 1.2 (length_points).**

$$\forall\,(i\,:\,\mathrm{MehrdadSixBases}.\mathrm{Interval}),\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{points}\,i).\mathrm{length}\,=\,\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{length}\,i$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.length_points` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.Interval.length_points`.

**Theorem 1.3 (points_sorted).**

$$\forall\,(i\,:\,\mathrm{MehrdadSixBases}.\mathrm{Interval}),\,\mathrm{List}.\mathrm{Pairwise}\,(\mathrm{fun}\,\mathrm{x1}\,\mathrm{x2}\,=>\,\mathrm{x1}\,<\,\mathrm{x2})\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{points}\,i)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.points_sorted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.points_sorted`.

**Theorem 1.4 (sorted_ext).**

$$\begin{aligned}\forall\,\{\mathrm{as}\,\mathrm{bs}\,:\,\mathrm{List}\,\mathbb{Z}\},\\\mathrm{List}.\mathrm{Pairwise}\,(\mathrm{fun}\,\mathrm{x1}\,\mathrm{x2}\,=>\,\mathrm{x1}\,<\,\mathrm{x2})\,\mathrm{as}\,\Rightarrow\\\mathrm{List}.\mathrm{Pairwise}\,(\mathrm{fun}\,\mathrm{x1}\,\mathrm{x2}\,=>\,\mathrm{x1}\,<\,\mathrm{x2})\,\mathrm{bs}\,\Rightarrow\,(\forall\,(z\,:\,\mathbb{Z}),\,z\,\in\,\mathrm{as}\,\iff\,z\,\in\,\mathrm{bs})\,\Rightarrow\,\mathrm{as}\,=\,\mathrm{bs}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.sorted_ext` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.sorted_ext`.

**Theorem 1.5 (inter_iff).**

$$\begin{aligned}\forall\,(i\,j\,:\,\mathrm{MehrdadSixBases}.\mathrm{Interval})\,(x\,:\,\mathbb{Z}),\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{inter}\,i\,j)\,x\,\iff\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,i\,x\,\land\,\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,j\,x\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inter_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.Interval.inter_iff`.

**Theorem 1.6 (filter_points).**

$$\begin{aligned}\forall\,(i\,j\,:\,\mathrm{MehrdadSixBases}.\mathrm{Interval}),\\\mathrm{List}.\mathrm{filter}\,(\mathrm{fun}\,x\,=>\,\mathrm{decide}\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,j\,x))\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{points}\,i)\,=\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{points}\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{inter}\,i\,j)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.filter_points` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.Interval.filter_points`.

**Theorem 1.7 (erode_iff).**

$$\begin{aligned}\forall\,(h\,:\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane})\,(k\,:\,\mathbb{N})\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\\\mathrm{MehrdadSixBases}.\mathrm{Halfplane}.\mathrm{Holds}\,(\mathrm{MehrdadSixBases}.\mathrm{Halfplane}.\mathrm{erode}\,h\,\mathrm{cast}\,k)\,p\,\iff\\\forall\,(q\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\,\mathrm{MehrdadSixBases}.\mathrm{InBox}\,k\,p\,q\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane}.\mathrm{Holds}\,h\,q\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.erode_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.erode_iff`.

**Theorem 1.8 (inner_iff).**

$$\begin{aligned}\forall\,(\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane})\,(k\,:\,\mathbb{N})\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\\\mathrm{MehrdadSixBases}.\mathrm{Inner}\,\mathrm{hs}\,k\,p\,\iff\,\forall\,(q\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\,\mathrm{MehrdadSixBases}.\mathrm{InBox}\,k\,p\,q\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{Poly}\,\mathrm{hs}\,q\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inner_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.inner_iff`.

**Theorem 1.9 (inner_subset).**

$$\begin{aligned}\forall\,(\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane})\,(k\,:\,\mathbb{N})\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\\\mathrm{MehrdadSixBases}.\mathrm{Inner}\,\mathrm{hs}\,k\,p\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{Poly}\,\mathrm{hs}\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inner_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.inner_subset`.

**Theorem 1.10 (clip_iff).**

$$\begin{aligned}\forall\,(i\,:\,\mathrm{MehrdadSixBases}.\mathrm{Interval})\,(y\,x\,:\,\mathbb{Z})\,(h\,:\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane}),\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,(\mathrm{MehrdadSixBases}.\mathrm{clip}\,i\,y\,h)\,x\,\iff\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,i\,x\,\land\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane}.\mathrm{Holds}\,h\,(x,\,y)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.clip_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.clip_iff`.

**Theorem 1.11 (clipped_iff).**

$$\begin{aligned}\forall\,(\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane})\,(k\,:\,\mathbb{N})\,(y\,x\,:\,\mathbb{Z})\,(i\,:\,\mathrm{MehrdadSixBases}.\mathrm{Interval}),\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,(\mathrm{MehrdadSixBases}.\mathrm{clipped}\,\mathrm{hs}\,k\,y\,i)\,x\,\iff\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,i\,x\,\land\,\mathrm{MehrdadSixBases}.\mathrm{Inner}\,\mathrm{hs}\,k\,(x,\,y)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.clipped_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.clipped_iff`.

**Theorem 1.12 (inner_zero).**

$$\begin{aligned}\forall\,(\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane})\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\\\mathrm{MehrdadSixBases}.\mathrm{Inner}\,\mathrm{hs}\,0\,p\,\iff\,\mathrm{MehrdadSixBases}.\mathrm{Poly}\,\mathrm{hs}\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inner_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.inner_zero`.

**Theorem 1.13 (inErosion_iff).**

$$\begin{aligned}\forall\,(\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane})\,(k\,:\,\mathbb{N})\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\\\mathrm{MehrdadSixBases}.\mathrm{inErosion}\,\mathrm{hs}\,k\,p\,=\,\mathrm{true}\,\iff\,\mathrm{MehrdadSixBases}.\mathrm{Inner}\,\mathrm{hs}\,k\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inErosion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.inErosion_iff`.

**Theorem 1.14 (inShell_iff).**

$$\begin{aligned}\forall\,(\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane})\,(n\,:\,\mathbb{N})\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\\\mathrm{MehrdadSixBases}.\mathrm{inShell}\,\mathrm{hs}\,n\,p\,=\,\mathrm{true}\,\iff\,\mathrm{MehrdadSixBases}.\mathrm{Shell}\,\mathrm{hs}\,n\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inShell_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.inShell_iff`.

**Theorem 1.15 (mem_shellNeighbors).**

$$\begin{aligned}\forall\,\{\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane}\}\,\{n\,:\,\mathbb{N}\}\,\{p\,q\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}\},\\q\,\in\,\mathrm{MehrdadSixBases}.\mathrm{shellNeighbors}\,\mathrm{hs}\,n\,p\,\iff\,\mathrm{MehrdadSixBases}.\mathrm{InBox}\,n\,p\,q\,\land\,\mathrm{MehrdadSixBases}.\mathrm{Shell}\,\mathrm{hs}\,n\,q\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.mem_shellNeighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.mem_shellNeighbors`.

**Theorem 1.16 (shellNeighbors_nodup).**

$$\begin{aligned}\forall\,(\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane})\,(n\,:\,\mathbb{N})\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\\(\mathrm{MehrdadSixBases}.\mathrm{shellNeighbors}\,\mathrm{hs}\,n\,p).\mathrm{Nodup}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.shellNeighbors_nodup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.shellNeighbors_nodup`.

**Theorem 1.17 (shell_iff_latticeShell).**

$$\begin{aligned}\forall\,\{\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane}\}\,\{K\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}\,\Rightarrow\,\mathrm{Prop}\},\\(\forall\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\,K\,p\,\iff\,\mathrm{MehrdadSixBases}.\mathrm{Poly}\,\mathrm{hs}\,p)\,\Rightarrow\\\forall\,(n\,:\,\mathbb{N})\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\,\mathrm{MehrdadSixBases}.\mathrm{LatticeShell}\,K\,n\,p\,\iff\,\mathrm{MehrdadSixBases}.\mathrm{Shell}\,\mathrm{hs}\,n\,p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.shell_iff_latticeShell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.shell_iff_latticeShell`.

**Theorem 1.18 (interval_shell_count).**

$$\begin{aligned}\forall\,(w\,\mathrm{outer}\,\mathrm{inner}\,:\,\mathrm{MehrdadSixBases}.\mathrm{Interval}),\\(\forall\,(x\,:\,\mathbb{Z}),\,\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,\mathrm{inner}\,x\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,\mathrm{outer}\,x)\,\Rightarrow\\(\mathrm{List}.\mathrm{filter}\\(\mathrm{fun}\,x\,=>\\\mathrm{decide}\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,\mathrm{outer}\,x)\,\mathrm{boolAnd}\,!\mathrm{decide}\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,\mathrm{inner}\,x))\\(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{points}\,w)).\mathrm{length}\,=\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{length}\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{inter}\,w\,\mathrm{outer})\,-\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{length}\,(\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{inter}\,w\,\mathrm{inner})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.interval_shell_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.interval_shell_count`.

**Theorem 1.19 (neighborhoodCount_eq).**

$$\begin{aligned}\forall\,\{\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane}\}\,\{n\,:\,\mathbb{N}\}\,\{\mathrm{rows}\,:\,\mathbb{Z}\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{Row}\},\\\mathrm{MehrdadSixBases}.\mathrm{RowsCorrect}\,\mathrm{hs}\,n\,\mathrm{rows}\,\Rightarrow\\\forall\,(p\,:\,\mathrm{MehrdadSixBases}.\mathrm{Point}),\\\mathrm{MehrdadSixBases}.\mathrm{neighborhoodCount}\,n\,\mathrm{rows}\,p\,=\,(\mathrm{MehrdadSixBases}.\mathrm{shellNeighbors}\,\mathrm{hs}\,n\,p).\mathrm{length}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.neighborhoodCount_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.neighborhoodCount_eq`.

**Theorem 1.20 (checkRow_sound).**

$$\begin{aligned}\forall\,\{\mathrm{hs}\,:\,\mathrm{List}\,\mathrm{MehrdadSixBases}.\mathrm{Halfplane}\}\,\{n\,:\,\mathbb{N}\}\,\{\mathrm{rows}\,:\,\mathbb{Z}\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{Row}\},\\\mathrm{MehrdadSixBases}.\mathrm{RowsCorrect}\,\mathrm{hs}\,n\,\mathrm{rows}\,\Rightarrow\\\forall\,\{x\,y\,:\,\mathbb{Z}\},\\\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,n\,\mathrm{rows}\,y\,=\,\mathrm{true}\,\Rightarrow\\\mathrm{MehrdadSixBases}.\mathrm{Shell}\,\mathrm{hs}\,n\,(x,\,y)\,\Rightarrow\\\mathrm{MehrdadSixBases}.\mathrm{threshold}\,n\,\leq\,(\mathrm{MehrdadSixBases}.\mathrm{shellNeighbors}\,\mathrm{hs}\,n\,(x,\,y)).\mathrm{length}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.checkRow_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.checkRow_sound`.

**Theorem 1.21 (mem_directions).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(a\,b\,:\,\mathbb{Z}),\\(a,\,b)\,\in\,\mathrm{MehrdadSixBases}.\mathrm{directions}\,n\,\iff\\(0\,\leq\,a\,\land\,a\,\leq\,\mathrm{cast}\,n)\,\land\,(-\mathrm{cast}\,n\,\leq\,b\,\land\,b\,\leq\,\mathrm{cast}\,n)\,\land\,(0\,<\,a\,\lor\,0\,<\,b)\,\land\,a.\mathrm{natAbs}.\mathrm{gcd}\,b.\mathrm{natAbs}\,=\,1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.mem_directions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.mem_directions`.

**Theorem 1.22 (facet_bounds).**

$$\begin{aligned}\forall\,\{n\,w\,:\,\mathbb{N}\}\,\{x\,y\,:\,\mathbb{Z}\},\\\mathrm{MehrdadSixBases}.\mathrm{Poly}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w)\,(x,\,y)\,\Rightarrow\\\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,\{\,\mathrm{lo}\,:=\,0,\,\mathrm{hi}\,:=\,\mathrm{cast}\,w\,\}\,x\,\land\,\mathrm{MehrdadSixBases}.\mathrm{Interval}.\mathrm{Holds}\,\{\,\mathrm{lo}\,:=\,0,\,\mathrm{hi}\,:=\,\mathrm{cast}\,w\,\}\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.facet_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.facet_bounds`.

**Theorem 1.23 (rowsCorrect_of_table).**

$$\begin{aligned}\forall\,\{n\,w\,:\,\mathbb{N}\}\,\{\mathrm{table}\,:\,\mathrm{MehrdadSixBases}.\mathrm{PackedRows}\},\\(\forall\,j\,\leq\,w,\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,w\,\mathrm{table}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w)\,n\,w\,\mathrm{cast}\,j)\,\Rightarrow\\\mathrm{MehrdadSixBases}.\mathrm{RowsCorrect}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w)\,n\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,w\,\mathrm{table})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.rowsCorrect_of_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.rowsCorrect_of_table`.

**Theorem 1.24 (baseBound_of_table).**

$$\begin{aligned}\forall\,\{n\,w\,:\,\mathbb{N}\}\,\{\mathrm{table}\,:\,\mathrm{MehrdadSixBases}.\mathrm{PackedRows}\},\\(\forall\,j\,\leq\,w,\,\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,w\,\mathrm{table}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w)\,n\,w\,\mathrm{cast}\,j)\,\Rightarrow\\(\forall\,j\,\leq\,w,\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,n\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,w\,\mathrm{table})\,\mathrm{cast}\,j\,=\,\mathrm{true})\,\Rightarrow\\\mathrm{MehrdadSixBases}.\mathrm{BaseBound}\,n\,w\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.baseBound_of_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.baseBound_of_table`.

**Theorem 1.25 (checkRows_at).**

$$\begin{aligned}\forall\,\{n\,w\,:\,\mathbb{N}\}\,\{\mathrm{table}\,:\,\mathrm{MehrdadSixBases}.\mathrm{PackedRows}\}\,\{\mathrm{start}\,\mathrm{size}\,j\,:\,\mathbb{N}\},\\\mathrm{MehrdadSixBases}.\mathrm{checkRows}\,n\,w\,\mathrm{table}\,\mathrm{start}\,\mathrm{size}\,=\,\mathrm{true}\,\Rightarrow\\\mathrm{start}\,\leq\,j\,\Rightarrow\\j\,<\,\mathrm{start}\,+\,\mathrm{size}\,\Rightarrow\\\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,w\,\mathrm{table}\,\mathrm{cast}\,j\,=\,\mathrm{MehrdadSixBases}.\mathrm{calcRow}\,(\mathrm{MehrdadSixBases}.\mathrm{facets}\,n\,w)\,n\,w\,\mathrm{cast}\,j\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.checkRows_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.checkRows_at`.

**Theorem 1.26 (checkCounts_at).**

$$\begin{aligned}\forall\,\{n\,w\,:\,\mathbb{N}\}\,\{\mathrm{table}\,:\,\mathrm{MehrdadSixBases}.\mathrm{PackedRows}\}\,\{\mathrm{start}\,\mathrm{size}\,j\,:\,\mathbb{N}\},\\\mathrm{MehrdadSixBases}.\mathrm{checkCounts}\,n\,w\,\mathrm{table}\,\mathrm{start}\,\mathrm{size}\,=\,\mathrm{true}\,\Rightarrow\\\mathrm{start}\,\leq\,j\,\Rightarrow\,j\,<\,\mathrm{start}\,+\,\mathrm{size}\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{checkRow}\,n\,(\mathrm{MehrdadSixBases}.\mathrm{tableRow}\,w\,\mathrm{table})\,\mathrm{cast}\,j\,=\,\mathrm{true}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.checkCounts_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.checkCounts_at`.

**Theorem 1.27 (cover).**

$$\begin{aligned}\forall\,\{P\,:\,\mathbb{N}\,\Rightarrow\,\mathrm{Prop}\}\,\{\mathrm{lo}\,\mathrm{mid}\,\mathrm{hi}\,:\,\mathbb{N}\},\\\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,P\,\mathrm{lo}\,\mathrm{mid}\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,P\,\mathrm{mid}\,\mathrm{hi}\,\Rightarrow\,\mathrm{MehrdadSixBases}.\mathrm{OnRows}\,P\,\mathrm{lo}\,\mathrm{hi}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadSixBases.cover`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.baseBound_of_table`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.checkCounts_at`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.checkRow_sound`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.checkRows_at`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.clip_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.clipped_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.cover`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.erode_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.facet_bounds`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.filter_points`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inErosion_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inShell_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inner_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inner_subset`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inner_zero`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.inter_iff`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.interval_shell_count`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.length_points`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.mem_directions`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.mem_points`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.mem_shellNeighbors`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.neighborhoodCount_eq`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.points_sorted`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.rowsCorrect_of_table`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.shellNeighbors_nodup`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.shell_iff_latticeShell`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker.sorted_ext`
