# Hopping operators on Klein-bottle and torus grids

## Abstract

Hopping operators with complex edge weights on Klein-bottle grids and torus grids, on functions with twisted periodicity; they are Hermitian if the twisting factors have modulus one.

Take the square grid whose vertices are the integer points (u,v) of the plane. The torus grid identifies (u,v) with (u+n,v) and with (u,v+m). The Klein-bottle grid identifies (u,v) with (u+n,v) and with (−u,v+m), so a walk of m steps upwards comes back with left and right exchanged. A function on one of these finite grids is a function on the plane grid with the corresponding symmetry. Edges are counted in the plane modulo the identifications, so parallel edges count separately and no lower bound on n and m is needed.

Every edge carries a complex number, its weight, and the hopping operator replaces the value at a vertex by the weighted sum of the values at the four neighbours. In physics this is a particle hopping on a square lattice, and the product of the weights around a square is the magnetic flux through it. Flux π means that this product is −1, which is half a flux quantum. The same operator describes staggered lattice fermions.

**Definition 1.1 (Twisted functions for the Klein bottle).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall h, \kappa \in \mathbb{C},\;\\&\quad \mathcal{K}_{n,m}(h,\kappa) = \{ f : \mathbb{Z}^{2} \to \mathbb{C} \mid \forall u, v \in \mathbb{Z},\;\\&\quad\quad f\left(u+n, v\right) = h f\left(u, v\right)\;\land\;f\left(-u, v+m\right) = \kappa f\left(u, v\right) \}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.kleinSpace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For h = κ = 1 these are the functions on the vertices of the Klein-bottle grid. Other factors h and κ appear when the phases of a weight are moved from the edges to the gluing conditions.

**Definition 1.2 (Twisted functions for the torus).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall h, k \in \mathbb{C},\;\\&\quad \mathcal{T}_{n,m}(h,k) = \{ f : \mathbb{Z}^{2} \to \mathbb{C} \mid \forall u, v \in \mathbb{Z},\;\\&\quad\quad f\left(u+n, v\right) = h f\left(u, v\right)\;\land\;f\left(u, v+m\right) = k f\left(u, v\right) \}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.torusSpace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For h = k = 1 these are the functions on the vertices of the n × m torus grid.

**Definition 1.3 (The hopping operator on the plane grid).**

$$\begin{aligned}&\forall a,b,f : \mathbb{Z}^{2} \to \mathbb{C},\;\forall u, v \in \mathbb{Z},\;\\&\quad (H_{a,b} f)(u,v) = a\left(u, v\right) f\left(u+1, v\right) + \overline{a\left(u-1, v\right)} f\left(u-1, v\right)\\&\quad\quad + b\left(u, v\right) f\left(u, v+1\right) + \overline{b\left(u, v-1\right)} f\left(u, v-1\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.hop` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here a(u,v) is the weight of the directed edge from (u,v) to (u+1,v), and b(u,v) is the weight of the directed edge from (u,v) to (u,v+1). A reversed edge has the complex conjugate weight.

**Definition 1.4 (Weights on the Klein-bottle grid).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\operatorname{KleinWeight}\left(n, m\right) = \{ (a,b) \mid a,b : \mathbb{Z}^{2} \to \mathbb{C},\;\forall u, v \in \mathbb{Z},\;\\&\quad a\left(u+n, v\right) = a\left(u, v\right)\;\land\;b\left(u+n, v\right) = b\left(u, v\right)\\&\quad \land\;a\left(-u-1, v+m\right) = \overline{a\left(u, v\right)}\;\land\;b\left(-u, v+m\right) = b\left(u, v\right) \}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.KleinWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The gluing map (u,v) ↦ (−u,v+m) sends the edge from (u,v) to (u+1,v) to the edge from (−u,v+m) to (−u−1,v+m). This is the reverse of the edge that starts at (−u−1,v+m), which explains the conjugate in the third condition. For a weight s the two functions are written a(s) and b(s).

The symmetry of the weight implies that the hopping operator maps twisted functions to twisted functions with the same factors. The restriction of the hopping operator to the functions with the factors h and κ is the operator of s:

$$
\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall s \in \operatorname{KleinWeight}\left(n, m\right),\;\forall h, \kappa \in \mathbb{C},\;\forall f \in \mathcal{K}_{n,m}(h,\kappa),\;\\&\quad D_{h,\kappa}\left(s\right) : \mathcal{K}_{n,m}(h,\kappa) \to \mathcal{K}_{n,m}(h,\kappa), \quad D_{h,\kappa}\left(s\right) f = H_{a_{s},b_{s}} f\end{aligned}
$$

The operator on the functions on the grid itself is the case h = κ = 1:

$$
\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall s \in \operatorname{KleinWeight}\left(n, m\right),\;D\left(s\right) = D_{1,1}\left(s\right)\end{aligned}
$$

**Definition 1.5 (Weights on the torus grid).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\operatorname{TorusWeight}\left(n, m\right) = \{ (a,b) \mid a,b : \mathbb{Z}^{2} \to \mathbb{C},\;\forall u, v \in \mathbb{Z},\;\\&\quad a\left(u+n, v\right) = a\left(u, v+m\right) = a\left(u, v\right)\;\land\;b\left(u+n, v\right) = b\left(u, v+m\right) = b\left(u, v\right) \}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.TorusWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the torus both identifications are translations, and the weights are doubly periodic. The operators of a weight are defined as before:

$$
\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall s \in \operatorname{TorusWeight}\left(n, m\right),\;\forall h, k \in \mathbb{C},\;\forall f \in \mathcal{T}_{n,m}(h,k),\;\\&\quad D_{h,k}\left(s\right) : \mathcal{T}_{n,m}(h,k) \to \mathcal{T}_{n,m}(h,k), \quad D_{h,k}\left(s\right) f = H_{a_{s},b_{s}} f, \quad D\left(s\right) = D_{1,1}\left(s\right)\end{aligned}
$$

**Definition 1.6 (Flux pi).**

$$\begin{aligned}&\forall a,b : \mathbb{Z}^{2} \to \mathbb{C},\;\operatorname{IsPiFlux}\left(a, b\right) \Leftrightarrow \forall u, v \in \mathbb{Z},\;\\&\quad \lvert a\left(u, v\right) \rvert = 1\;\land\;\lvert b\left(u, v\right) \rvert = 1\\&\quad \land\;a\left(u, v\right)\,b\left(u+1, v\right)\,\overline{a\left(u, v+1\right)}\,\overline{b\left(u, v\right)} = -1\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.IsPiFlux` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four factors belong to the four sides of the unit square with lower left corner (u,v), traversed counterclockwise. The sets KleinFluxWeight(n,m) and TorusFluxWeight(n,m) consist of the weights on the two grids that satisfy this condition.

**Definition 1.7 (Row holonomy).**

$$\begin{aligned}&\forall n \in \mathbb{N},\;\forall a : \mathbb{Z}^{2} \to \mathbb{C},\;\forall v \in \mathbb{Z},\;\operatorname{rowHol}\left(n, a, v\right) = \prod_{0 \leq u < n} a\left(u, v\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.rowHol` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the product of the weights along the closed walk from (0,v) to (n,v). For a weight s on a grid of width n put h(s) = rowHol(n,a(s),0), the product along the row v = 0.

**Definition 1.8 (Column holonomy).**

$$\begin{aligned}&\forall m \in \mathbb{N},\;\forall b : \mathbb{Z}^{2} \to \mathbb{C},\;\operatorname{colHol}\left(m, b\right) = \prod_{0 \leq v < m} b\left(0, v\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.colHol` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The walk from (0,0) to (0,m) is closed on both grids. For a weight s on a grid of height m put κ(s) = colHol(m,b(s)).

**Definition 1.9 (The reference weight).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;nm \text{ even} \Rightarrow r = \operatorname{refWeight}\left(n, m\right) \in \operatorname{KleinFluxWeight}\left(n, m\right),\;\forall u, v \in \mathbb{Z},\;\\&\quad a_{r}\left(u, v\right) = \begin{cases} 1, & n \text{ even} \\ (-1)^{v}, & n \text{ odd} \end{cases} \qquad b_{r}\left(u, v\right) = \begin{cases} (-1)^{u}, & n \text{ even} \\ 1, & n \text{ odd} \end{cases}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.refWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All weights are signs, and exactly one side of every unit square has the weight −1. For even n the minus signs sit on the vertical edges of the odd columns, for odd n on the horizontal edges of the odd rows.

**Definition 1.10 (The reference weight on the torus).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;nm \text{ even} \Rightarrow t = \operatorname{refTorusWeight}\left(n, m\right) \in \operatorname{TorusFluxWeight}\left(n, m\right),\\&\quad \forall u, v \in \mathbb{Z},\;a_{t}\left(u, v\right) = a_{r}\left(u, v\right)\;\land\;b_{t}\left(u, v\right) = b_{r}\left(u, v\right), \quad r = \operatorname{refWeight}\left(n, m\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.refTorusWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The same signs are compatible with the identifications of the torus.

**Definition 1.11 (The inner product over the vertices).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall f,g : \mathbb{Z}^{2} \to \mathbb{C},\;\langle f,g \rangle_{n,m} = \sum_{0 \leq u < n} \sum_{0 \leq v < m} \overline{f\left(u, v\right)}\,g\left(u, v\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.boxInner` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The points with 0 ≤ u < n and 0 ≤ v < m represent every vertex of either grid exactly once.

**Theorem 1.12 (Hermiticity).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\\&\quad ( \forall s \in \operatorname{KleinWeight}\left(n, m\right),\;\forall h, \kappa \in \mathbb{C},\;\lvert h \rvert = 1 \Rightarrow \lvert \kappa \rvert = 1 \Rightarrow\\&\quad\quad \forall f, g \in \mathcal{K}_{n,m}(h,\kappa),\;\langle f, D_{h,\kappa}\left(s\right) g \rangle_{n,m} = \langle D_{h,\kappa}\left(s\right) f, g \rangle_{n,m} )\\&\quad \land\;( \forall s \in \operatorname{TorusWeight}\left(n, m\right),\;\forall h, k \in \mathbb{C},\;\lvert h \rvert = 1 \Rightarrow \lvert k \rvert = 1 \Rightarrow\\&\quad\quad \forall f, g \in \mathcal{T}_{n,m}(h,k),\;\langle f, D_{h,k}\left(s\right) g \rangle_{n,m} = \langle D_{h,k}\left(s\right) f, g \rangle_{n,m} )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.grid_hermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weights are arbitrary complex numbers here. The flux condition is not needed.

The proof is a summation by parts. Shifting the summation variable moves a neighbour from one factor to the other, and the boundary terms cancel because the twisting factors have modulus one. On the Klein bottle the shift in the vertical direction also reflects the row, and the sum over a full row does not change under this reflection.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.IsPiFlux`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.KleinWeight`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.TorusWeight`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.boxInner`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.colHol`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.grid_hermitian`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.hop`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.kleinSpace`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.refTorusWeight`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.refWeight`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.rowHol`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/HoppingOperator.torusSpace`
