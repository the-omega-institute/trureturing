# Zero modes and gap on the torus grid

## Abstract

On a torus grid with even sides a flux-pi hopping operator is singular in exactly one gauge class, where it has four zero modes, and its gap has a closed formula.

The n × m torus grid has the integer points (u,v) as vertices, where (u,v) is identified with (u+n,v) and with (u,v+m). A weight s gives a complex number a(u,v) to the edge from (u,v) to (u+1,v) and a complex number b(u,v) to the edge from (u,v) to (u,v+1), with the same periodicity, and the complex conjugate to the reversed edge. The hopping operator D(s) replaces the value of a function at a vertex by the weighted sum of its values at the four neighbours.

The weight has flux π if all weights have modulus one and their product around every unit square is −1. Its holonomies are the product h(s) of the weights along the row v = 0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.

Both sides are even in the theorems below. The first theorem describes the kernel, and the second one gives the least absolute value of an eigenvalue.

**Theorem 1.1 (Zero modes on the torus).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow n \text{ even} \Rightarrow m \text{ even} \Rightarrow \forall s \in \operatorname{TorusFluxWeight}\left(n, m\right),\;\\&\quad \operatorname{dim} \operatorname{Ker} D\left(s\right) = \begin{cases} 4, & h\left(s\right) = (-1)^{n/2} \land \kappa\left(s\right) = (-1)^{m/2} \\ 0, & \text{otherwise} \end{cases}\\&\quad \land\;( h\left(s\right) = (-1)^{n/2} \Rightarrow \kappa\left(s\right) = (-1)^{m/2} \Rightarrow\\&\quad\quad \exists \text{ basis } ( \psi_{p,q} )_{p,q \in \{0,1\}} \text{ of } \operatorname{Ker} D\left(s\right),\;\forall p, q \in \{0,1\},\;\forall u, v \in \mathbb{Z},\;\\&\quad\quad\quad \lvert \psi_{p,q}\left(u, v\right) \rvert = \begin{cases} 1, & u - p \text{ even},\;v - q \text{ even} \\ 0, & \text{otherwise} \end{cases} )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/TorusModes.torus_zero_modes` (`✓ std3`). ∎

*Citation.* Nathan Seiberg, Wucheng Zhang (2026). *Tori, Klein Bottles, and Modulo 8 Parity/Time-reversal Anomalies of 2+1d Staggered Fermions*. DOI: [10.48550/arXiv.2601.01191](https://doi.org/10.48550/arXiv.2601.01191). URL: <https://arxiv.org/abs/2601.01191>.

*Commentary.*

The gauge classes of the weights with flux π are given by their two holonomies, so exactly one class is singular. For the real weights this is one of four classes. In the singular class there is one zero mode for each residue class of (u,v) modulo 2, so two zero modes live on each colour of the checkerboard.

As on the Klein-bottle grid, after a gauge transformation the kernel consists of the functions that change the sign under u ↦ u+2 and under v ↦ v+2. Both gluing maps are translations, so the four values at the points with coordinates 0 and 1 are free if the holonomies match, and all are zero otherwise.

The number 4 for this case is contained in Table 3 of the paper of N. Seiberg and W. Zhang on staggered lattice fermions.

The evenness of the sides cannot be dropped. On the grid with n = 1 and m = 2 the weight with a(0,0) = i, a(0,1) = −i, b(0,0) = 1 and b(0,1) = −1 has flux π. Its operator is zero, because each horizontal loop contributes i − i and the two vertical edges cancel. So the kernel has dimension 2, which agrees with the entry for one odd side in the same table. This example is computed by hand and is not part of the theorem.

**Theorem 1.2 (The gap on the torus).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow n \text{ even} \Rightarrow m \text{ even} \Rightarrow \forall s \in \operatorname{TorusFluxWeight}\left(n, m\right),\;\\&\quad ( \forall \alpha, \beta \in \mathbb{R},\;h\left(s\right) = e^{2 i \alpha} \Rightarrow \kappa\left(s\right) = e^{2 i \beta} \Rightarrow\\&\quad\quad \min \{ \lvert \nu \rvert \mid \nu \in \operatorname{Eig}\left(D\left(s\right)\right) \} = 2 \sqrt{\sin^{2} ( \delta_{n/2}\left(\alpha\right) / (n/2) ) + \sin^{2} ( \delta_{m/2}\left(\beta\right) / (m/2) )} )\\&\quad \land\;( s \text{ real} \Rightarrow \forall x, y \in \mathbb{R},\;\\&\quad\quad x = \begin{cases} 0, & h\left(s\right) = (-1)^{n/2} \\ \sin(\pi/n), & \text{otherwise} \end{cases} \Rightarrow y = \begin{cases} 0, & \kappa\left(s\right) = (-1)^{m/2} \\ \sin(\pi/m), & \text{otherwise} \end{cases} \Rightarrow\\&\quad\quad \min \{ \lvert \nu \rvert \mid \nu \in \operatorname{Eig}\left(D\left(s\right)\right) \} = 2 \sqrt{x^{2} + y^{2}} )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/TorusModes.torus_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Eig denotes the set of eigenvalues, and δ with the index N and the argument t is the distance of t − πN/2 from the integer multiples of π. A weight is real if all its values are 1 or −1.

Plane waves diagonalise the square of the reference operator, with the values 4cos²φ + 4cos²ω for wave numbers φ and ω whose possible values are fixed by the holonomies. In contrast to the Klein-bottle grid, the two wave numbers are independent for every size, so there are no exceptional cases.

The gap formula needs even sides too. For n = 3 and m = 2 the weight with a(u,v) = −i(−1) to the power v and b(u,v) = (−1) to the power v has flux π, h = i and κ = −1. The constant functions are zero modes, while the formula with α = π/4 and β = π/2 would give 2 sin(π/3). This example is computed by hand and is not part of the theorem.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/TorusModes.torus_gap`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/TorusModes.torus_zero_modes`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/KleinGap](KleinGap.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/KleinZeroModes](KleinZeroModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/TwistedModes](TwistedModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/WeightClasses](WeightClasses.md)
