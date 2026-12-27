# The index of an operator that exchanges two parities

## Abstract

An operator that anticommutes with a parity maps the vectors of even parity to those of odd parity, and the index of this map does not depend on the operator. For a normal operator the index is the difference of the numbers of zero modes of the two parities. On a bipartite graph it is the difference of the sizes of the two colour classes, and on the torus and Klein-bottle grids with two even sides it is zero.

Let P be an operator on a finite-dimensional space V, with the eigenspaces V(+) and V(−) for the eigenvalues 1 and −1. If an operator D satisfies DP = −PD, it maps V(+) to V(−) and V(−) to V(+). The typical example is a bipartite graph. There P is multiplication by 1 on the black vertices and by −1 on the white vertices, and D is the operator that hops along the edges.

The first two theorems belong to linear algebra and are standard. They show which zero modes are forced by counting, and they are applied below to graphs and to the grids on the torus and the Klein bottle.

**Definition 1.1 (The map between the two parities).**

$$\begin{aligned}&\forall K \text{ field},\;\forall V \text{ vector space over } K,\;\forall D, P \in \operatorname{End}\left(V\right),\;D P = - P D \Rightarrow\\&\quad V_{+} = \operatorname{Ker}\left(P-1\right),\;V_{-} = \operatorname{Ker}\left(P+1\right),\;D_{+} : V_{+} \to V_{-},\;D_{+} x = D x\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.plusToMinus` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For x in V(+) one has P(Dx) = −D(Px) = −Dx, so D maps V(+) to V(−). The index of a linear map between finite-dimensional spaces is the dimension of its kernel minus the dimension of its cokernel. It is written index below.

**Theorem 1.2 (The index does not depend on the operator).**

$$\begin{aligned}&\forall K \text{ field},\;\forall V \text{ finite-dimensional over } K,\;\forall D, P \in \operatorname{End}\left(V\right),\;D P = - P D \Rightarrow\\&\quad \operatorname{index}\left(D_{+}\right) = \operatorname{dim} V_{+} - \operatorname{dim} V_{-}\\&\quad \land\;( 2 \neq 0 \text{ in } K \Rightarrow P^{2} = 1 \Rightarrow\\&\quad\quad P\left(N\right) \subseteq N\;\land\;\operatorname{tr}\left(P | N\right) = \operatorname{index}\left(D_{+}\right)\;\text{ for } N = \cup_{j \geq 0} \operatorname{Ker} D^{j}\\&\quad\quad \land\;( \operatorname{Ker} D = \operatorname{Ker} D^{2} \Rightarrow P\left(\operatorname{Ker} D\right) \subseteq \operatorname{Ker} D\;\land\;\operatorname{tr}\left(P | \operatorname{Ker} D\right) = \operatorname{index}\left(D_{+}\right) ) )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.index_odd_operator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here tr(P|N) is the trace of the restriction of P to N, and the index is read as an element of K in the last two lines. The first formula is the rank–nullity theorem for the map from V(+) to V(−), which Mathlib contains as LinearMap.index_eq_of_finiteDimensional. The proof given here concerns the trace formulas.

For the trace formula, split V into the generalised kernel N and the space on which D is invertible, which is Fitting's decomposition. Both parts are invariant under P. On the second part conjugation by D turns P into −P, so the trace of P is zero there, and the trace of P on N equals the trace on V.

The trace formulas need P² = 1 and 2 ≠ 0. For D = 0 and P = 2 on a complex line V(+) and V(−) are zero, so the index is 0, while the trace is 2. In characteristic 2 take D = 0 and P = 1 on a line. Then V(+) and V(−) are both the whole line, so the index is 0, while the trace is 1. The last line needs its condition on the kernel. Take the 2 × 2 matrix D with the rows (0,1) and (0,0) and P = diag(1,−1). The index is 0, and P has the trace 1 on the kernel of D.

**Theorem 1.3 (Normal operators).**

$$\begin{aligned}&\forall V \text{ finite-dimensional complex inner product space},\;\forall D, P \in \operatorname{End}\left(V\right),\;\\&\quad D^{*} D = D D^{*} \Rightarrow P^{2} = 1 \Rightarrow D P = - P D \Rightarrow\\&\quad\quad P\left(\operatorname{Ker} D\right) \subseteq \operatorname{Ker} D\;\land\;\operatorname{tr}\left(P | \operatorname{Ker} D\right) = \operatorname{index}\left(D_{+}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.index_normal_operator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A normal operator, for instance a Hermitian one, has the same kernel as its square. So the index is the number of zero modes with parity 1 minus the number of zero modes with parity −1.

**Definition 1.4 (The degree of a vertex).**

$$\begin{aligned}&\forall V,E \text{ finite sets},\;\forall \sigma,\tau : E \to V,\;\forall p \in V,\;\operatorname{deg}(p) = \lvert \{ e \in E \mid \sigma\left(e\right) = p \} \rvert + \lvert \{ e \in E \mid \tau\left(e\right) = p \} \rvert\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.edgeDegree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The multigraph has the vertex set V and an edge from σ(e) to τ(e) for every element e of E. Parallel edges are allowed.

**Definition 1.5 (The hopping operator of a graph).**

$$\begin{aligned}&\forall V,E \text{ finite sets},\;\forall \sigma,\tau : E \to V,\;\forall w,z : E \to \mathbb{C},\;\forall f : V \to \mathbb{C},\;\forall p \in V,\;\\&\quad (H_{w,z} f)(p) = \sum_{\sigma\left(e\right) = p} w\left(e\right) f\left(\tau\left(e\right)\right) + \sum_{\tau\left(e\right) = p} z\left(e\right) f\left(\sigma\left(e\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.graphHop` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two weights w(e) and z(e) belong to the two directions of the edge e and are independent of each other.

**Definition 1.6 (The colour parity).**

$$\begin{aligned}&\forall V \text{ set},\;\forall c : V \to \{0,1\},\;\forall f : V \to \mathbb{C},\;\forall p \in V,\;(P_{c} f)(p) = \begin{cases} f\left(p\right), & c\left(p\right) = 1 \\ -f\left(p\right), & c\left(p\right) = 0 \end{cases}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.colourParity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Vertices with c(p) = 1 are called black and vertices with c(p) = 0 white.

**Theorem 1.7 (Bipartite graphs).**

$$\begin{aligned}&\forall V,E \text{ finite sets},\;\forall \sigma,\tau : E \to V,\;\forall c : V \to \{0,1\},\;( \forall e \in E,\;c\left(\sigma\left(e\right)\right) \neq c\left(\tau\left(e\right)\right) ) \Rightarrow\\&\quad \forall w,z : E \to \mathbb{C},\;H_{w,z} P_{c} = - P_{c} H_{w,z}\\&\quad \land\;\operatorname{index}\left((H_{w,z})_{+}\right) = \lvert \{ p \in V \mid c\left(p\right) = 1 \} \rvert - \lvert \{ p \in V \mid c\left(p\right) = 0 \} \rvert\\&\quad \land\;4\,\operatorname{index}\left((H_{w,z})_{+}\right) = \sum_{c\left(p\right) = 1} (4 - \operatorname{deg}(p)) - \sum_{c\left(p\right) = 0} (4 - \operatorname{deg}(p))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.graph_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The condition on c says that every edge joins a black vertex to a white one. The map H(+) goes from the functions on the black vertices to the functions on the white ones. The second line counts vertices: at least | |B| − |W| | zero modes exist for any choice of weights if B and W are the colour classes.

The third line holds because the degrees of the black vertices and those of the white vertices have the same sum, the number of edges. On a surface cut into squares, 4 − deg(p) measures the curvature concentrated at p. So the index is a quarter of the difference of the total curvatures on the two colours, and the Euler characteristic is a quarter of their sum.

**Definition 1.8 (The checkerboard parity on the Klein-bottle grid).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;n \text{ even} \Rightarrow m \text{ even} \Rightarrow \forall f \in \mathcal{K}_{n,m}(1,1),\;\forall u, v \in \mathbb{Z},\;(P f)(u,v) = (-1)^{u+v} f\left(u, v\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.kleinParity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The space K(1,1) consists of the functions f with f(u+n,v) = f(u,v) and f(−u,v+m) = f(u,v), the functions on the Klein-bottle grid. The parity of u+v is well defined on the grid because n and m are even.

**Definition 1.9 (The checkerboard parity on the torus grid).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;n \text{ even} \Rightarrow m \text{ even} \Rightarrow \forall f \in \mathcal{T}_{n,m}(1,1),\;\forall u, v \in \mathbb{Z},\;(P f)(u,v) = (-1)^{u+v} f\left(u, v\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.torusParity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The space T(1,1) consists of the functions f with f(u+n,v) = f(u,v) and f(u,v+m) = f(u,v), the functions on the torus grid.

**Theorem 1.10 (The index on the two grids is zero).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow n \text{ even} \Rightarrow m \text{ even} \Rightarrow\\&\quad ( \forall s \in \operatorname{KleinWeight}\left(n, m\right),\;D\left(s\right) P = - P D\left(s\right)\;\land\;\operatorname{index}\left(D\left(s\right)_{+}\right) = 0 )\\&\quad \land\;( \forall s \in \operatorname{TorusWeight}\left(n, m\right),\;D\left(s\right) P = - P D\left(s\right)\;\land\;\operatorname{index}\left(D\left(s\right)_{+}\right) = 0 )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.grid_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here D(s) is the hopping operator of an arbitrary complex weight s on the edges of the grid, and P is the checkerboard parity. Both colours have nm/2 vertices.

For weights with flux π this explains why zero modes come in pairs of opposite parity, two on the Klein bottle and four on the torus. It also shows that no counting argument protects them.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.colourParity`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.edgeDegree`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.graphHop`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.graph_index`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.grid_index`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.index_normal_operator`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.index_odd_operator`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.kleinParity`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.plusToMinus`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/ChiralIndex.torusParity`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/KleinZeroModes](KleinZeroModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/TorusModes](TorusModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/WeightClasses](WeightClasses.md)
