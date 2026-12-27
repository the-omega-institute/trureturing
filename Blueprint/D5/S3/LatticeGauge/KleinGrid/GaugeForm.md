# The gauge form of hopping operators with flux pi

## Abstract

On a Klein-bottle grid or a torus grid with an even number of vertices, multiplication by a phase at every vertex turns the hopping operator of any weight with flux pi into one explicit operator on functions with twisted periodicity.

The Klein-bottle grid has the integer points (u,v) as vertices, where (u,v) is identified with (u+n,v) and with (−u,v+m). It has n·m vertices and 2·n·m edges. A weight s gives a complex number a(u,v) to the edge from (u,v) to (u+1,v) and a complex number b(u,v) to the edge from (u,v) to (u,v+1), compatible with the identifications, and the complex conjugate to the reversed edge. The hopping operator D(s) replaces the value of a function at a vertex by the weighted sum of its values at the four neighbours.

The weight has flux π if all weights have modulus one and their product around every unit square is −1. Its holonomies are the product h(s) of the weights along the row v = 0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.

The torus grid is defined in the same way, with (u,v) identified with (u+n,v) and with (u,v+m).

Two weights can look different and still give the same physics. If every value of a function is multiplied by a phase that depends on the vertex, the operator takes the same form with other weights. If n·m is even, the theorem below uses this freedom to replace all weights with flux π by one simple choice of signs. The price is a factor in the periodicity conditions of the functions.

**Definition 1.1 (Groups of phases).**

$$\begin{aligned}&\forall S \subseteq \mathbb{C},\;\operatorname{IsPhaseGroup}\left(S\right) \Leftrightarrow -1 \in S\;\land\;( \forall x, y \in S,\;x y \in S )\\&\quad \land\;( \forall x \in S,\;x^{-1} \in S )\;\land\;( \forall x \in S,\;\lvert x \rvert = 1 )\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/GaugeForm.IsPhaseGroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The largest example is the circle of all complex numbers of modulus one, and the smallest is the set of the two signs 1 and −1.

**Definition 1.2 (Gauge transformations).**

$$\begin{aligned}&\forall \mu,a,b,c,d : \mathbb{Z}^{2} \to \mathbb{C},\;\operatorname{IsGauge}\left(\mu, a, b, c, d\right) \Leftrightarrow \forall u, v \in \mathbb{Z},\;\\&\quad c\left(u, v\right) = \mu\left(u, v\right)\,a\left(u, v\right)\,\overline{\mu\left(u+1, v\right)}\;\land\;d\left(u, v\right) = \mu\left(u, v\right)\,b\left(u, v\right)\,\overline{\mu\left(u, v+1\right)}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/GaugeForm.IsGauge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pair (a,b) consists of the old weights and the pair (c,d) of the new ones. Each edge gets the phase of its start and the conjugate phase of its end.

The spaces in the theorem are defined by twisted periodicity. The space K(h,κ) consists of the complex functions f on the integer points with f(u+n,v) = h f(u,v) and f(−u,v+m) = κ f(u,v), and T(h,κ) of those with f(u+n,v) = h f(u,v) and f(u,v+m) = κ f(u,v). For h = κ = 1 these are the functions on the two grids.

The reference weight takes the value 1 on the horizontal edges and (−1) to the power u on the vertical edges starting at (u,v) if n is even. If n is odd, it takes the value (−1) to the power v on the horizontal edges starting at (u,v) and 1 on the vertical edges. It has flux π, and both holonomies are 1. This weight exists only for even n·m, because no weight made of signs has flux π if n·m is odd.

**Theorem 1.3 (Every flux-pi operator is a twisted reference operator).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;nm \text{ even} \Rightarrow\\&\quad ( \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right),\;\exists \mu : \mathbb{Z}^{2} \to \mathbb{C},\;\exists \phi \in \operatorname{Iso}\left(\mathcal{K}_{n,m}(h_{s},\kappa_{s}), \mathcal{K}_{n,m}(1,1)\right),\\&\quad\quad ( \forall u, v \in \mathbb{Z},\;\lvert \mu\left(u, v\right) \rvert = 1 )\\&\quad\quad \land\;( \forall f \in \mathcal{K}_{n,m}(h_{s},\kappa_{s}),\;\forall u, v \in \mathbb{Z},\;(\phi f)(u,v) = \mu\left(u, v\right) f\left(u, v\right) )\\&\quad\quad \land\;( \forall f \in \mathcal{K}_{n,m}(h_{s},\kappa_{s}),\;D\left(s\right) (\phi f) = \phi ( D_{h_{s},\kappa_{s}}\left(r\right) f ) ) )\\&\quad \land\;( \forall s \in \operatorname{TorusFluxWeight}\left(n, m\right),\;\exists \mu : \mathbb{Z}^{2} \to \mathbb{C},\;\exists \phi \in \operatorname{Iso}\left(\mathcal{T}_{n,m}(h_{s},\kappa_{s}), \mathcal{T}_{n,m}(1,1)\right),\\&\quad\quad ( \forall u, v \in \mathbb{Z},\;\lvert \mu\left(u, v\right) \rvert = 1 )\\&\quad\quad \land\;( \forall f \in \mathcal{T}_{n,m}(h_{s},\kappa_{s}),\;\forall u, v \in \mathbb{Z},\;(\phi f)(u,v) = \mu\left(u, v\right) f\left(u, v\right) )\\&\quad\quad \land\;( \forall f \in \mathcal{T}_{n,m}(h_{s},\kappa_{s}),\;D\left(s\right) (\phi f) = \phi ( D_{h_{s},\kappa_{s}}\left(t\right) f ) ) )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/GaugeForm.grid_gauge_form` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here r and t are the reference weights of the two grids, h(s) and κ(s) are the row and column holonomies of s, and Iso denotes the set of linear isomorphisms. The operator of s and the reference operator on twisted functions differ only by multiplication with phases, so they have the same spectrum, and the absolute values of their eigenfunctions agree.

The argument is the usual one for gauge fields. Two weights with flux π have a quotient with trivial product around every square, so on the plane grid they differ by a function μ of modulus one, normalised by μ(0,0) = 1. This function need not be invariant under the identifications. Its behaviour under the two identifications is exactly the twist by the holonomies.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/GaugeForm.IsGauge`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/GaugeForm.IsPhaseGroup`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/GaugeForm.grid_gauge_form`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
