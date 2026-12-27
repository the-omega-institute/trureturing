# Zero modes on the Klein-bottle grid

## Abstract

A flux-pi hopping operator on a Klein-bottle grid with an even number of vertices has either no zero modes or exactly two. The two holonomies decide which case occurs, and the zero modes have explicit formulas and supports.

The Klein-bottle grid has the integer points (u,v) as vertices, where (u,v) is identified with (u+n,v) and with (−u,v+m). It has n·m vertices and 2·n·m edges. A weight s gives a complex number a(u,v) to the edge from (u,v) to (u+1,v) and a complex number b(u,v) to the edge from (u,v) to (u,v+1), compatible with the identifications, and the complex conjugate to the reversed edge. The hopping operator D(s) replaces the value of a function at a vertex by the weighted sum of its values at the four neighbours.

The weight has flux π if all weights have modulus one and their product around every unit square is −1. Its holonomies are the product h(s) of the weights along the row v = 0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.

A zero mode is a nonzero function in the kernel of D(s). The three theorems below give the kernel for the reference weight by formulas, the dimension of the kernel for every weight, and the vertices at which the zero modes live. The space K(h,κ) consists of the functions f on the integer points of the plane with f(u+n,v) = h f(u,v) and f(−u,v+m) = κ f(u,v). So K(1,1) is the space of functions on the grid. The hopping operator on K(h,κ) for the weight s is written with the indices h and κ.

**Theorem 1.1 (The kernel for the reference weight).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow n \text{ even} \Rightarrow\\&\quad ( m \text{ even} \Rightarrow\\&\quad\quad \operatorname{Ker} D_{(-1)^{n/2},(-1)^{m/2}}\left(r\right) = \operatorname{span} \{ \operatorname{cos}(\pi u/2) \operatorname{cos}(\pi v/2),\;\operatorname{cos}(\pi u/2) \sin(\pi v/2) \}\\&\quad\quad \land\;\operatorname{Ker} D_{(-1)^{n/2},-(-1)^{m/2}}\left(r\right) = \operatorname{span} \{ \sin(\pi u/2) \sin(\pi v/2),\;\sin(\pi u/2) \operatorname{cos}(\pi v/2) \} )\\&\quad \land\;( m \text{ odd} \Rightarrow \forall \sigma \in \{1,-1\},\;\\&\quad\quad \operatorname{Ker} D_{(-1)^{n/2},i \sigma (-1)^{(m-1)/2}}\left(r\right) = \operatorname{span} \{ \operatorname{cos}(\pi u/2)\,e^{i \sigma \pi v/2},\;\sin(\pi u/2)\,e^{-i \sigma \pi v/2} \} )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/KleinZeroModes.klein_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here r is the reference weight, which for even n is 1 on the horizontal edges and (−1) to the power u on the vertical edges starting at (u,v). The functions in the spans are functions of (u,v), and the spans are complex. The operator has the row factor h = (−1) to the power n/2 in all three lines, and the column factor varies.

Because of flux π, the square of the operator is the sum of the squares of its horizontal and its vertical part, and both parts are Hermitian. So a function lies in the kernel exactly if both parts vanish on it, which means that it changes its sign under u ↦ u+2 and under v ↦ v+2. Such a function is determined by its values on the four points with coordinates 0 and 1. The gluing condition then cuts the number of free values from four to two.

**Theorem 1.2 (The number of zero modes).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow nm \text{ even} \Rightarrow \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right),\;\\&\quad \operatorname{dim} \operatorname{Ker} D\left(s\right) = \begin{cases} 2, & n \text{ even} \land h\left(s\right) = (-1)^{n/2} \land \kappa\left(s\right)^{2} = (-1)^{m} \\ 0, & \text{otherwise} \end{cases}\\&\quad \land\;( s \text{ real} \Rightarrow \operatorname{dim} \operatorname{Ker} D\left(s\right) = \begin{cases} 2, & n \text{ even} \land m \text{ even} \land h\left(s\right) = (-1)^{n/2} \\ 0, & \text{otherwise} \end{cases} )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/KleinZeroModes.klein_nullity` (`✓ std3`). ∎

*Citation.* Nathan Seiberg, Wucheng Zhang (2026). *Tori, Klein Bottles, and Modulo 8 Parity/Time-reversal Anomalies of 2+1d Staggered Fermions*. DOI: [10.48550/arXiv.2601.01191](https://doi.org/10.48550/arXiv.2601.01191). URL: <https://arxiv.org/abs/2601.01191>.

*Commentary.*

A weight is real if all its values are 1 or −1. Then κ(s) is a sign and its square is 1, which explains the second line. Of the four real classes on a grid with even n and m, two are singular and two are invertible, and the column holonomy plays no role. If exactly one of n and m is odd, then every real weight gives an invertible operator.

N. Seiberg and W. Zhang list the number 2 for the singular boundary conditions of staggered lattice fermions on Klein bottles with even nm, in Table 4 of their paper. The formula above gives the number for every grid size with even nm and for all complex weights with flux π.

For odd nm the number can be 1, as another entry of the same table shows. The smallest example is n = m = 1 with a(0,0) = b(0,0) = i. Each loop contributes i − i = 0, so the operator on the one-dimensional space of functions is zero. This example is computed by hand and is not part of the theorem.

**Theorem 1.3 (Where the zero modes live).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow n \text{ even} \Rightarrow\\&\quad \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right),\;h\left(s\right) = (-1)^{n/2} \Rightarrow\\&\quad ( m \text{ even} \Rightarrow \kappa\left(s\right) = (-1)^{m/2} \Rightarrow \exists \psi, \xi \in \mathcal{K}_{n,m}(1,1),\;\operatorname{Ker} D\left(s\right) = \operatorname{span} \{\psi,\xi\}\\&\quad\quad \land\;( \forall u, v \in \mathbb{Z},\;\lvert \psi\left(u, v\right) \rvert = \begin{cases} 1, & u \text{ even},\;v \text{ even} \\ 0, & \text{otherwise} \end{cases}\;\land\;\lvert \xi\left(u, v\right) \rvert = \begin{cases} 1, & u \text{ even},\;v \text{ odd} \\ 0, & \text{otherwise} \end{cases} ) )\\&\quad \land\;( m \text{ even} \Rightarrow \kappa\left(s\right) = -(-1)^{m/2} \Rightarrow \exists \psi, \xi \in \mathcal{K}_{n,m}(1,1),\;\operatorname{Ker} D\left(s\right) = \operatorname{span} \{\psi,\xi\}\\&\quad\quad \land\;( \forall u, v \in \mathbb{Z},\;\lvert \psi\left(u, v\right) \rvert = \begin{cases} 1, & u \text{ odd},\;v \text{ odd} \\ 0, & \text{otherwise} \end{cases}\;\land\;\lvert \xi\left(u, v\right) \rvert = \begin{cases} 1, & u \text{ odd},\;v \text{ even} \\ 0, & \text{otherwise} \end{cases} ) )\\&\quad \land\;( m \text{ odd} \Rightarrow \kappa\left(s\right)^{2} = -1 \Rightarrow \exists \psi, \xi \in \mathcal{K}_{n,m}(1,1),\;\operatorname{Ker} D\left(s\right) = \operatorname{span} \{\psi,\xi\}\\&\quad\quad \land\;( \forall u, v \in \mathbb{Z},\;\lvert \psi\left(u, v\right) \rvert = \begin{cases} 1, & u \text{ even} \\ 0, & u \text{ odd} \end{cases}\;\land\;\lvert \xi\left(u, v\right) \rvert = \begin{cases} 1, & u \text{ odd} \\ 0, & u \text{ even} \end{cases} ) )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/KleinZeroModes.klein_zero_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For even m the grid has a checkerboard colouring, and the vertices of one colour are those with even u+v. In both cases one zero mode lives on each colour, on a quarter of all vertices. If κ(s) = (−1) to the power m/2, both live on the even columns, and for the other sign both live on the odd columns.

The absolute values do not depend on the gauge, because the zero modes of s are the zero modes of the reference operator multiplied by phases.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinZeroModes.klein_kernel`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinZeroModes.klein_nullity`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/KleinZeroModes.klein_zero_modes`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/TwistedModes](TwistedModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/WeightClasses](WeightClasses.md)
