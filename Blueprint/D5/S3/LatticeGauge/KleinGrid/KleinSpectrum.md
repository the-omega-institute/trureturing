# The spectrum on the Klein-bottle grid

## Abstract

The spectrum with multiplicities of every flux-pi hopping operator on a Klein-bottle grid with an even number of vertices, and the decomposition of the operator on the orientation double cover.

The Klein-bottle grid has the integer points (u,v) as vertices, where (u,v) is identified with (u+n,v) and with (−u,v+m). It has n·m vertices and 2·n·m edges. A weight s gives a complex number a(u,v) to the edge from (u,v) to (u+1,v) and a complex number b(u,v) to the edge from (u,v) to (u,v+1), compatible with the identifications, and the complex conjugate to the reversed edge. The hopping operator D(s) replaces the value of a function at a vertex by the weighted sum of its values at the four neighbours.

The weight has flux π if all weights have modulus one and their product around every unit square is −1. Its holonomies are the product h(s) of the weights along the row v = 0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.

For even nm the row holonomy of a weight with flux π is a sign, and the column holonomy can be any phase κ, the exponential of iα. The two theorems describe the spectrum of D(s) in terms of h and α, and the relation to the torus of twice the height.

The numbers in the first theorem come from the following trigonometric modes. Put φ(k) = (α+πk)/m. For even k let Λ(h,k) be the set of all angles θ in the closed interval from 0 to π for which the exponential of inθ is h. For odd k take the same condition in the open interval. A mode is the product of cos(θu) for even k, or sin(θu) for odd k, with the exponential of iφ(k)v.

**Theorem 1.1 (Spectrum with multiplicities).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow nm \text{ even} \Rightarrow\\&\quad \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right),\;\forall \alpha \in \mathbb{R},\;\kappa\left(s\right) = e^{i \alpha} \Rightarrow\\&\quad ( \operatorname{Spec}(D\left(s\right)^{2}) = [\,4 \operatorname{cos}^{2} \theta + 4 \operatorname{cos}^{2} \varphi_{k}\left(\alpha\right) \mid 0 \leq k < 2m,\;\theta \in \Lambda_{n}\left(h\left(s\right), k\right)\,] )\\&\quad \land\;( n \text{ even} \Rightarrow \operatorname{Spec}(D\left(s\right)) = [\,\pm 2 \sqrt{\operatorname{cos}^{2} \theta + \operatorname{cos}^{2} \varphi_{k}\left(\alpha\right)} \mid 0 \leq k < 2m,\;\theta \in \Lambda_{n}\left(h\left(s\right), k\right),\;\theta < \pi/2\,]\\&\quad\quad + [\,(-1)^{k}\,2 \operatorname{cos} \varphi_{k}\left(\alpha\right) \mid 0 \leq k < 2m,\;\pi/2 \in \Lambda_{n}\left(h\left(s\right), k\right)\,] )\\&\quad \land\;( n \text{ odd} \Rightarrow \operatorname{Spec}(D\left(s\right)) = [\,\pm 2 \sqrt{\operatorname{cos}^{2} \theta + \operatorname{cos}^{2} \varphi_{k}\left(\alpha\right)} \mid 0 \leq k < m,\;\theta \in \Lambda_{n}\left(h\left(s\right), k\right)\,] )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/KleinSpectrum.klein_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Square brackets denote multisets: a value is listed once for every pair (k,θ), and the sign ± lists both signs. Spec is the multiset of the roots of the characteristic polynomial, so the formulas include all multiplicities. The plus sign between two multisets adds the multiplicities.

A phase at every vertex turns D(s) into the reference operator on functions twisted by h(s) and κ(s), and the modes diagonalise the square of that operator. The operator itself pairs the mode with angle θ and the mode with angle π − θ if n is even, and the modes for k and k + m if n is odd. On such a pair it acts by a real symmetric matrix with trace zero and rows (A,B) and (B,−A), where A and B are twice the two cosines up to signs. Its eigenvalues are the two square roots of the sum of the squares of A and B. For even n the modes with θ = π/2 are unpaired, and they are eigenvectors.

The hypothesis that nm is even cannot be dropped. On the grid with one vertex, n = m = 1, the weight with a(0,0) = b(0,0) = i has flux π. Each of the two loops contributes i − i, so the operator is zero and has the single eigenvalue 0. For h = κ = i the first and the third clause would list the value 0 twice. This example is computed by hand and is not part of the theorem.

**Definition 1.2 (The lifted weight).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall s \in \operatorname{KleinWeight}\left(n, m\right),\;\operatorname{cover}\left(s\right) \in \operatorname{TorusWeight}\left(n, 2m\right),\\&\quad \forall u, v \in \mathbb{Z},\;a_{\operatorname{cover}\left(s\right)}\left(u, v\right) = a_{s}\left(u, v\right)\;\land\;b_{\operatorname{cover}\left(s\right)}\left(u, v\right) = b_{s}\left(u, v\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/KleinSpectrum.cover` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Applying the gluing map (u,v) ↦ (−u,v+m) twice gives the translation by 2m in the vertical direction. So the torus of size n × 2m covers the Klein-bottle grid twice, and every weight lifts to it.

**Theorem 1.3 (The orientation double cover).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall s \in \operatorname{KleinWeight}\left(n, m\right),\;\forall h \in \{1,-1\},\;\forall \kappa \in \mathbb{C},\;\\&\quad ( \exists \psi \in \operatorname{Iso}\left(\mathcal{K}_{n,m}(h,\kappa) \times \mathcal{K}_{n,m}(h,-\kappa), \mathcal{T}_{n,2m}(h,\kappa^{2})\right),\\&\quad\quad ( \forall f \in \mathcal{K}_{n,m}(h,\kappa),\;\forall g \in \mathcal{K}_{n,m}(h,-\kappa),\;\psi\left(f, g\right) = f + g )\\&\quad\quad \land\;( \forall f \in \mathcal{K}_{n,m}(h,\kappa),\;\forall g \in \mathcal{K}_{n,m}(h,-\kappa),\;\\&\quad\quad\quad D_{h,\kappa^{2}}\left(\operatorname{cover}\left(s\right)\right) \psi\left(f, g\right) = \psi\left(D_{h,\kappa}\left(s\right) f, D_{h,-\kappa}\left(s\right) g\right) ) )\\&\quad \land\;( \forall F : \mathbb{Z}^{2} \to \mathbb{C},\;F \in \mathcal{K}_{n,m}(h,\kappa) \Leftrightarrow F \in \mathcal{T}_{n,2m}(h,\kappa^{2})\\&\quad\quad \land\;\forall u, v \in \mathbb{Z},\;F\left(-u, v+m\right) = \kappa F\left(u, v\right) )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/KleinSpectrum.klein_double_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here K(h,κ) is the space of functions f on the plane grid with f(u+n,v) = h f(u,v) and f(−u,v+m) = κ f(u,v), and T is the corresponding space for the torus, with f(u,v+2m) in place of f(−u,v+m). The operators with two indices are the hopping operators on these spaces, and Iso is the set of linear isomorphisms.

The deck map sends a function F on the double cover to F(−u,v+m). Its square is multiplication by the square of κ, so its eigenvalues are κ and −κ. The theorem splits the operator on the torus according to these two eigenvalues. For κ = 0 all these spaces are zero. Neither flux π nor modulus one is needed here. The condition h = ±1 is needed. For h = i and κ = 1 the two spaces K are zero, while the space T has dimension 2nm.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinSpectrum.cover`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinSpectrum.klein_double_cover`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinSpectrum.klein_spectrum`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/TwistedModes](TwistedModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/WeightClasses](WeightClasses.md)
