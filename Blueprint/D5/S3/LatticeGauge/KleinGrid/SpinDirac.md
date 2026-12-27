# The lattice Dirac operator on the flat Klein bottle

## Abstract

If the number of lattice points in the first direction is even, the lattice Dirac operator on the flat Klein bottle with a pin structure splits into two hopping operators with flux pi, and it has zero modes only for the two pin-plus structures that are periodic under the translation in the first direction.

The Dirac operator is a first-order differential operator on fields with two components, called spinors. On a square lattice the derivatives are replaced by differences of the values at the two neighbours in each direction. The two directions are coupled to two anticommuting Hermitian 2 × 2 matrices with square 1, written γ with the index 1 or 2.

On the flat Klein bottle the plane lattice is glued by (u,v) ↦ (u+n,v) and by (u,v) ↦ (−u,v+m). A pin structure tells how spinors are glued. It is given by a sign ε for the first map and by a number c for the second one, where c² = 1 for type pin⁺ and c² = −1 for type pin⁻.

**Definition 1.1 (Spinors on the Klein bottle).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;\forall \gamma_{2} \in \mathbb{C}^{2 \times 2},\;\forall \varepsilon, c \in \mathbb{C},\;\mathcal{S}_{n,m}(\varepsilon,c) = \{ \psi : \mathbb{Z}^{2} \to \mathbb{C}^{2} \mid \forall u, v \in \mathbb{Z},\;\\&\quad \psi\left(u+n, v\right) = \varepsilon \psi\left(u, v\right)\;\land\;\psi\left(-u, v+m\right) = c\,\gamma_{2} \psi\left(u, v\right) \}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/SpinDirac.spinorSpace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The second matrix commutes with itself and anticommutes with the first one, so multiplication by it covers the reflection of the first direction.

**Definition 1.2 (The difference operator).**

$$\begin{aligned}&\forall \gamma_{1},\gamma_{2} \in \mathbb{C}^{2 \times 2},\;\forall \psi : \mathbb{Z}^{2} \to \mathbb{C}^{2},\;\forall u, v \in \mathbb{Z},\;\\&\quad (\mathcal{D} \psi)(u,v) = -i ( \gamma_{1} ( \psi\left(u+1, v\right) - \psi\left(u-1, v\right) ) + \gamma_{2} ( \psi\left(u, v+1\right) - \psi\left(u, v-1\right) ) )\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/SpinDirac.diracHop` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Up to a factor this is the usual symmetric difference quotient. The factor −i makes the operator Hermitian.

**Definition 1.3 (The lattice Dirac operator).**

$$\begin{aligned}&\forall \gamma_{1},\gamma_{2} \in \mathbb{C}^{2 \times 2},\;\operatorname{IsCliffordPair}\left(\gamma_{1}, \gamma_{2}\right) \Rightarrow \forall n, m \in \mathbb{N},\;\forall \varepsilon, c \in \mathbb{C},\;\forall \psi \in \mathcal{S}_{n,m}(\varepsilon,c),\\&\quad \mathcal{D}_{\varepsilon,c} : \mathcal{S}_{n,m}(\varepsilon,c) \to \mathcal{S}_{n,m}(\varepsilon,c), \quad \mathcal{D}_{\varepsilon,c} \psi = \mathcal{D} \psi\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/SpinDirac.dirac` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The difference operator maps spinors with the gluing conditions for (ε,c) to spinors with the same conditions. The hypothesis on the two matrices says that they are Hermitian with square 1 and anticommute.

The comparison uses the Klein-bottle grid with the same gluing maps. Its functions are the complex functions f on the integer points with f(u+n,v) = f(u,v) and f(−u,v+m) = f(u,v), and they form the space K(1,1). A weight s with flux π gives a number of modulus one to every directed edge such that the product around every unit square is −1. The hopping operator D(s) sums the values at the four neighbours with these weights. The holonomies h(s) and κ(s) are the products of the weights along the row v = 0 and along the column u = 0.

**Theorem 1.4 (The Dirac operator splits into two hopping operators).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;n \text{ even} \Rightarrow \forall \gamma_{1},\gamma_{2} \in \mathbb{C}^{2 \times 2},\;\operatorname{IsCliffordPair}\left(\gamma_{1}, \gamma_{2}\right) \Rightarrow \forall \varepsilon, c \in \mathbb{C},\;\\&\quad \forall s, t \in \operatorname{KleinFluxWeight}\left(n, m\right),\;h\left(s\right) = \varepsilon (-1)^{n/2} \Rightarrow h\left(t\right) = \varepsilon (-1)^{n/2} \Rightarrow\\&\quad \kappa\left(s\right) = c\,i^{-m} \Rightarrow \kappa\left(t\right) = -(-1)^{m} c\,i^{-m} \Rightarrow\\&\quad\quad \exists \phi \in \operatorname{Iso}\left(\mathcal{K}_{n,m}(1,1) \times \mathcal{K}_{n,m}(1,1), \mathcal{S}_{n,m}(\varepsilon,c)\right),\;\forall f, g \in \mathcal{K}_{n,m}(1,1),\;\\&\quad\quad\quad ( \forall u, v \in \mathbb{Z},\;\Vert \phi\left(f, g\right)(u,v) \Vert^{2} = \lvert f\left(u, v\right) \rvert^{2} + \lvert g\left(u, v\right) \rvert^{2} )\\&\quad\quad\quad \land\;\mathcal{D}_{\varepsilon,c} \phi\left(f, g\right) = \phi\left(D\left(s\right) f, D\left(t\right) g\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/SpinDirac.dirac_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Iso denotes the set of linear isomorphisms. The first line of the conclusion says that the isomorphism preserves the length at every vertex, so it is unitary. For even m the two hopping operators have the column holonomies c(−1) to the power m/2 and its negative. For odd m the two holonomies agree, and one can take t = s, so the Dirac operator is two copies of one hopping operator.

The proof is the spin diagonalisation of staggered lattice fermions. Write the spinor at (u,v) as the product of i to the power u+v, the first matrix to the power u, the second matrix to the power v, and a new spinor. The matrices then disappear from the operator, and the anticommutation leaves a sign on the vertical edges that gives flux π. The gluing conditions keep one matrix, whose two eigenvectors separate the two components.

The number n has to be even. For n = 1, m = 2 and ε = c = 1 the Dirac operator has a kernel of dimension 2, while every hopping operator with flux π on this grid is invertible, so there is no such splitting.

**Theorem 1.5 (Which pin structures have zero modes).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow n \text{ even} \Rightarrow \forall \gamma_{1},\gamma_{2} \in \mathbb{C}^{2 \times 2},\;\operatorname{IsCliffordPair}\left(\gamma_{1}, \gamma_{2}\right) \Rightarrow\\&\quad \forall \varepsilon, c \in \mathbb{C},\;\lvert c \rvert = 1 \Rightarrow\\&\quad\quad \operatorname{dim} \operatorname{Ker} \mathcal{D}_{\varepsilon,c} = \begin{cases} 4, & \varepsilon = 1 \land c^{2} = 1 \\ 0, & \text{otherwise} \end{cases}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/SpinDirac.dirac_zero_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The eight pin structures are the cases ε = ±1 with c = ±1 or c = ±i. Exactly two of them have zero modes. They are of type pin⁺, and the spinors are periodic along the first direction, the direction that is reflected. This holds for all sizes n × m with even n. If ε is not 1 or −1, the gluing rules are compatible only for the spinor that is zero everywhere, so the kernel is zero as well.

By the splitting, the kernel is the sum of the kernels of two hopping operators with flux π on the Klein-bottle grid. Such an operator has a kernel of dimension two if the row holonomy is (−1) to the power n/2 and the square of the column holonomy is (−1) to the power m, and it is invertible otherwise. The first condition gives ε = 1 and the second one gives c² = 1.

In the continuum the constant spinors that are fixed by the second gluing matrix play the same role. The lattice operator doubles each direction, which multiplies their number by four.

Two examples show that the hypotheses on n and c are needed. For n = m = 1 and ε = c = 1 the operator is zero and the kernel has dimension 2. For n = 4, m = 1, ε = 1 and c = √2 − 1, a number of modulus different from 1, the kernel has dimension 2 although c² is not 1. The first example is computed by hand, the second one numerically, and they are not part of the theorem.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/SpinDirac.dirac`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/SpinDirac.diracHop`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/SpinDirac.dirac_equiv`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/SpinDirac.dirac_zero_modes`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/SpinDirac.spinorSpace`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/KleinZeroModes](KleinZeroModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/PinStructures](PinStructures.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/TwistedModes](TwistedModes.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/WeightClasses](WeightClasses.md)
