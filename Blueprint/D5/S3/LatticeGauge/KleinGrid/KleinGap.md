# The spectral gap on the Klein-bottle grid

## Abstract

A closed formula for the smallest absolute value of an eigenvalue of a flux-pi hopping operator on a Klein-bottle grid with an even number of vertices, for all holonomies.

The Klein-bottle grid has the integer points (u,v) as vertices, where (u,v) is identified with (u+n,v) and with (−u,v+m). It has n·m vertices and 2·n·m edges. A weight s gives a complex number a(u,v) to the edge from (u,v) to (u+1,v) and a complex number b(u,v) to the edge from (u,v) to (u,v+1), compatible with the identifications, and the complex conjugate to the reversed edge. The hopping operator D(s) replaces the value of a function at a vertex by the weighted sum of its values at the four neighbours.

The weight has flux π if all weights have modulus one and their product around every unit square is −1. Its holonomies are the product h(s) of the weights along the row v = 0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.

For even nm the row holonomy h(s) is a sign, and the column holonomy is the exponential of iα for some real α. The absolute values of the eigenvalues of D(s) are twice the square roots of cos²θ + cos²φ, where θ runs over the angles for which the exponential of inθ is h(s), and φ over the numbers (α+πk)/m. The smallest of them is found by minimising the two squares.

**Definition 1.1 (The horizontal contribution).**

$$\begin{aligned}&\forall n \in \mathbb{N},\;\forall h \in \mathbb{C},\;\operatorname{gapA}\left(n, h\right) = \begin{cases} \sin(\pi/(2n)), & n \text{ odd} \\ 0, & n \text{ even},\;h = (-1)^{n/2} \\ \sin(\pi/n), & n \text{ even},\;h \neq (-1)^{n/2} \end{cases}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/KleinGap.gapA` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a sign h this is the least absolute value of the cosine of an angle θ for which the exponential of inθ is h.

**Definition 1.2 (The vertical contribution).**

$$\begin{aligned}&\forall m \in \mathbb{N},\;\forall \alpha \in \mathbb{R},\;\delta_{m}\left(\alpha\right) = \min_{z \in \mathbb{Z}} \lvert \alpha - \pi m/2 - \pi z \rvert\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/KleinGap.phaseDist` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the distance of α − πm/2 from the integer multiples of π, a number between 0 and π/2. The least absolute value of the cosine of the numbers (α+πk)/m is the sine of δ/m.

**Theorem 1.3 (The gap for all holonomies).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow nm \text{ even} \Rightarrow\\&\quad \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right),\;\forall \alpha \in \mathbb{R},\;\kappa\left(s\right) = e^{i \alpha} \Rightarrow\\&\quad ( ( n = 1 \lor ( n = 2 \land h\left(s\right) = 1 ) ) \land m \text{ even} \Rightarrow\\&\quad\quad \min \{ \lvert \nu \rvert \mid \nu \in \operatorname{Eig}\left(D\left(s\right)\right) \} = 2 \sqrt{1 + \sin^{2} ( \delta_{m/2}\left(\alpha/2\right) / (m/2) )} )\\&\quad \land\;( \neg ( ( n = 1 \lor ( n = 2 \land h\left(s\right) = 1 ) ) \land m \text{ even} ) \Rightarrow\\&\quad\quad \min \{ \lvert \nu \rvert \mid \nu \in \operatorname{Eig}\left(D\left(s\right)\right) \} = 2 \sqrt{\operatorname{gapA}\left(n, h\left(s\right)\right)^{2} + \sin^{2} ( \delta_{m}\left(\alpha\right) / m )} )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/KleinGap.klein_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Eig denotes the set of eigenvalues. The second case is the general one. For n ≥ 3 both cosine and sine modes with every relevant angle exist, so the two squares can be minimised independently. In the two exceptional cases the only angles are 0 and π. The sine modes vanish there, so only even k occur, and the minimisation in the vertical direction runs over half as many numbers.

The value is zero exactly when the operator has zero modes, that is for even n, h(s) = (−1) to the power n/2 and δ = 0.

For odd nm the formula fails. The weight with a(0,0) = b(0,0) = i on the grid with one vertex has flux π and the operator zero, while the formula would give at least 2 sin(π/2) = 2. This example is computed by hand and is not part of the theorem.

**Theorem 1.4 (The gap for invertible real weights).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow n \text{ even} \Rightarrow m \text{ even} \Rightarrow\\&\quad \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right),\;s \text{ real} \Rightarrow \operatorname{Ker} D\left(s\right) = 0 \Rightarrow\\&\quad ( 4 \leq n \Rightarrow \min \{ \lvert \nu \rvert \mid \nu \in \operatorname{Eig}\left(D\left(s\right)\right) \} = 2 \sin(\pi/n)\\&\quad\quad \land\;\operatorname{dim} \operatorname{Ker}\left(D\left(s\right) - 2 \sin(\pi/n)\right) = 2\;\land\;\operatorname{dim} \operatorname{Ker}\left(D\left(s\right) + 2 \sin(\pi/n)\right) = 2 )\\&\quad \land\;( n = 2 \Rightarrow \min \{ \lvert \nu \rvert \mid \nu \in \operatorname{Eig}\left(D\left(s\right)\right) \} = \begin{cases} 2, & \kappa\left(s\right) = (-1)^{m/2} \\ 2 \sqrt{1 + \sin^{2}(\pi/m)}, & \kappa\left(s\right) = -(-1)^{m/2} \end{cases} )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/KleinGap.klein_real_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A weight is real if all its values are 1 or −1. The value for n ≥ 4 does not depend on m. It tends to zero as the grid gets wider, and each of the two eigenvalues closest to zero has multiplicity two.

For real weights and even m the number α can be taken as 0 or π, and then δ = 0. An invertible real weight has the row holonomy −(−1) to the power n/2, which leaves the sine of π/n as the only contribution.

The remaining real weights with even nm are covered by the theorem before. For odd n ≥ 3 and even m one has δ = 0 as well, and the gap is 2 sin(π/(2n)).

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinGap.gapA`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinGap.klein_gap`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinGap.klein_real_gap`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinGap.phaseDist`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/KleinSpectrum](KleinSpectrum.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/KleinZeroModes](KleinZeroModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/TwistedModes](TwistedModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/WeightClasses](WeightClasses.md)
