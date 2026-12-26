# Trigonometric modes on the Klein-bottle grid

## Abstract

Products of a cosine or sine in the horizontal direction and an exponential in the vertical direction form a basis of the twisted functions on a Klein-bottle grid, and the square of the reference operator is diagonal in this basis.

Fix a sign h and a phase κ, and consider the complex functions f on the integer points of the plane with f(u+n,v) = h f(u,v) and f(−u,v+m) = κ f(u,v). For h = κ = 1 these are the functions on the Klein-bottle grid, in which (u,v) is identified with (u+n,v) and with (−u,v+m). The space of all these functions is written K(h,κ).

On a torus one would use plane waves. Here the second condition reflects the horizontal direction, so the plane waves with the horizontal wave numbers θ and −θ have to be combined to a cosine or a sine. Which of the two is allowed depends on the parity of the vertical wave number.

**Definition 1.1 (Vertical wave numbers).**

$$\begin{aligned}&\forall m, k \in \mathbb{N},\;\forall \alpha \in \mathbb{R},\;\varphi_{k}\left(\alpha\right) = (\alpha + \pi k) / m\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/TwistedModes.phi` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If κ is the exponential of iα, then the exponential of i m φ is κ for even k and −κ for odd k.

**Definition 1.2 (Horizontal angles).**

$$\begin{aligned}&\forall n, k \in \mathbb{N},\;\forall h \in \mathbb{C},\;1 \leq n \Rightarrow\\&\quad \Lambda_{n}\left(h, k\right) = \begin{cases} \{ \theta \in [0,\pi] \mid e^{i n \theta} = h \}, & k \text{ even} \\ \{ \theta \in (0,\pi) \mid e^{i n \theta} = h \}, & k \text{ odd} \end{cases}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/TwistedModes.theta` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This finite set depends on k only through its parity. The endpoints 0 and π are excluded for odd k because the sine vanishes there.

**Definition 1.3 (The modes).**

$$\begin{aligned}&\forall m, k \in \mathbb{N},\;\forall \alpha, \theta \in \mathbb{R},\;\forall u, v \in \mathbb{Z},\;\\&\quad e_{k,\theta}(u,v) = \begin{cases} \operatorname{cos}(\theta u)\,e^{i \varphi_{k}\left(\alpha\right) v}, & k \text{ even} \\ \sin(\theta u)\,e^{i \varphi_{k}\left(\alpha\right) v}, & k \text{ odd} \end{cases}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/TwistedModes.kleinMode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Under (u,v) ↦ (−u,v+m) the cosine is unchanged and the sine changes its sign. This compensates the sign in the vertical factor.

**Theorem 1.4 (The modes are a basis of eigenvectors).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow \forall h \in \{1,-1\},\;\forall \alpha \in \mathbb{R},\;\forall \kappa \in \mathbb{C},\;\kappa = e^{i \alpha} \Rightarrow\\&\quad ( ( e_{k,\theta} \mid 0 \leq k < 2m,\;\theta \in \Lambda_{n}\left(h, k\right) ) \text{ is a basis of } \mathcal{K}_{n,m}(h,\kappa)\\&\quad\quad \land\;( nm \text{ even} \Rightarrow \forall k < 2m,\;\forall \theta \in \Lambda_{n}\left(h, k\right),\;\\&\quad\quad\quad ( D_{h,\kappa}\left(r\right) )^{2} e_{k,\theta} = ( 4 \operatorname{cos}^{2} \theta + 4 \operatorname{cos}^{2} \varphi_{k}\left(\alpha\right) )\,e_{k,\theta} ) )\\&\quad \land\;\operatorname{dim} \mathcal{K}_{n,m}(h,\kappa) = nm\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/TwistedModes.klein_mode_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The operator D with the argument r is the hopping operator of the reference weight. For even n this weight is 1 on the horizontal edges and (−1) to the power u on the vertical edges starting at (u,v). For odd n it is (−1) to the power v on the horizontal edges and 1 on the vertical edges. The operator sends a function to the sum of its four neighbouring values, multiplied by these signs.

A twisted function is determined by its values at the points with 0 ≤ u < n and 0 ≤ v < m, so the dimension is at most nm. The modes are linearly independent because different modes differ in the vertical wave number or in the horizontal angle. Counting the angles for even and odd k shows that there are nm of them.

The condition that h is 1 or −1 cannot be dropped. For f in the space the two gluing rules give κ h f(−u,v) = f(u+n,v+m) = κ f(−u−n,v) and f(−u,v) = h f(−u−n,v). So h² = 1 if κ and f are not zero. For every other h the space is zero, and its dimension is not nm.

In the square of the operator the terms that move once horizontally and once vertically cancel, because the flux is π. What remains is a double step in each direction, and a double step multiplies a mode by twice the cosine of the doubled angle. Adding the four returning paths gives the stated value.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/TwistedModes.kleinMode`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/TwistedModes.klein_mode_basis`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/TwistedModes.phi`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/TwistedModes.theta`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
