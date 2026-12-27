# Zero modes under a change of the weights

## Abstract

On a Klein-bottle grid the hopping operator of a generic real weight is invertible, and a dimerisation of strength d turns the zero modes of a flux-pi weight into a gap of exactly twice the smaller of the numbers |d| and 1.

The Klein-bottle grid has the integer points (u,v) as vertices, where (u,v) is identified with (u+n,v) and with (−u,v+m). It has n·m vertices and 2·n·m edges. A weight s gives a complex number a(u,v) to the edge from (u,v) to (u+1,v) and a complex number b(u,v) to the edge from (u,v) to (u,v+1), compatible with the identifications, and the complex conjugate to the reversed edge. The hopping operator D(s) replaces the value of a function at a vertex by the weighted sum of its values at the four neighbours.

The weight has flux π if all weights have modulus one and their product around every unit square is −1. Its holonomies are the product h(s) of the weights along the row v = 0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.

On a grid with even sides the checkerboard colours have equally many vertices, so the zero modes of a weight with flux π are not forced by counting. The first theorem says that they disappear for almost all real weights, and it holds for every grid size. The second one gives a one-parameter family of weights for which the size of the resulting gap is known exactly.

**Definition 1.1 (Real weights).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall s \in \operatorname{KleinWeight}\left(n, m\right),\;s \text{ real} \Leftrightarrow \forall u, v \in \mathbb{Z},\;a_{s}\left(u, v\right) \in \mathbb{R}\;\land\;b_{s}\left(u, v\right) \in \mathbb{R}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.IsRealWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

KleinWeight(n,m) is the set of all complex weights on the edges of the grid. The values need not have modulus one.

**Definition 1.2 (Edge coordinates).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall s \in \operatorname{KleinWeight}\left(n, m\right),\;\forall u < n,\;\forall v < m,\\&\quad x_{(u,v)}\left(s\right) = \operatorname{Re} a_{s}\left(u, v\right), \quad y_{(u,v)}\left(s\right) = \operatorname{Re} b_{s}\left(u, v\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.edgeCoord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are 2nm real numbers, one for each edge of the grid.

**Theorem 1.3 (Generic real weights have no zero modes).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow\\&\quad ( s \mapsto (x\left(s\right),y\left(s\right)) ) \in \operatorname{Bij}\left(\{ s \in \operatorname{KleinWeight}\left(n, m\right) \mid s \text{ real} \}, \mathbb{R}^{2nm}\right)\\&\quad \land\;( \exists p \in \mathbb{R}[ x_{(u,v)}, y_{(u,v)} \mid 0 \leq u < n,\;0 \leq v < m ],\;p \neq 0\\&\quad\quad \land\;\forall s \in \operatorname{KleinWeight}\left(n, m\right),\;s \text{ real} \Rightarrow ( p\left(x\left(s\right), y\left(s\right)\right) \neq 0 \Leftrightarrow D\left(s\right) \text{ invertible} ) )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.klein_generic_invertible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The singular real weights are therefore the zero set of one nonzero polynomial in 2nm real variables, so they form a closed set of measure zero.

The polynomial is the determinant of the operator, and it is not the zero polynomial because some real weight has an invertible operator. For even n one can take a real weight with flux π and the row holonomy −(−1) to the power n/2. For odd n one can take the weight 1 on all horizontal edges and 0 on all vertical edges. A function f in the kernel then satisfies f(u+2,v) = −f(u,v). Going n double steps gives f = −f, because n is odd and f(u+2n,v) = f(u,v).

**Definition 1.4 (Dimerisation).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;m \text{ even} \Rightarrow \forall s \in \operatorname{KleinWeight}\left(n, m\right),\;\forall d \in \mathbb{R},\;s^{(d)} \in \operatorname{KleinWeight}\left(n, m\right),\;\forall u, v \in \mathbb{Z},\;\\&\quad a_{s^{(d)}}\left(u, v\right) = a_{s}\left(u, v\right)\;\land\;b_{s^{(d)}}\left(u, v\right) = (1 + d (-1)^{v})\,b_{s}\left(u, v\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.dimerise` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertical edges between the rows v and v+1 become alternately stronger and weaker. The evenness of m makes this compatible with the gluing.

**Theorem 1.5 (The gap after dimerisation).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow m \text{ even} \Rightarrow \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right),\;\operatorname{Ker} D\left(s\right) \neq 0 \Rightarrow\\&\quad \forall d \in \mathbb{R},\;\min \{ \lvert \nu \rvert \mid \nu \in \operatorname{Eig}\left(D\left(s^{(d)}\right)\right) \} = 2 \operatorname{min}\left(\lvert d \rvert, 1\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.klein_dimerised_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Eig denotes the set of eigenvalues. For small d the gap opens linearly, from |d| = 1 on it has the constant value 2, and it does not depend on the size of the grid. For a real weight s the dimerised weight is real too.

The square of the operator stays diagonal in the trigonometric modes. A mode with horizontal angle θ and vertical wave number φ now has the value 4cos²θ + 4d² + 4(1 − d²)cos²φ. The last two terms are an average of 4d² and 4 with the weights 1 − cos²φ and cos²φ, so they are at least 4 min(d²,1). For |d| ≤ 1 equality holds for the original zero modes, where cosθ = cosφ = 0, and for |d| ≥ 1 it holds for the modes with cosθ = 0 and cos²φ = 1, which exist because the operator has zero modes and m is even.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.IsRealWeight`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.dimerise`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.edgeCoord`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.klein_dimerised_gap`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.klein_generic_invertible`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/ChiralIndex](ChiralIndex.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/KleinZeroModes](KleinZeroModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/TorusModes](TorusModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/TwistedModes](TwistedModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/WeightClasses](WeightClasses.md)
