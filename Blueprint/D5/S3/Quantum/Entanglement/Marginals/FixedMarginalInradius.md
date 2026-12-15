# Positivity with two maximally mixed marginals

## Abstract

Sharp Hilbert–Schmidt positivity bounds in the two fixed-marginal slice.

Write V for the real space of Hermitian matrices with both partial traces zero. The joint center c is the normalized identity, and r is the indicated radius. BallPSD(R) asserts that c + X is positive semidefinite for every X in V with Hilbert–Schmidt norm at most R.

**Theorem 1.1 (The exact lower envelope of unit quadratic forms).**

$$\operatorname{min}_{X,v}\quad \langle v,(c+X)v\rangle=\frac{1}{k\ell }-R\sqrt{1-\frac{1}{k^{2}}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.exact_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In Quantum Geometry §13.1 let the local dimensions satisfy 2 ≤ k ≤ ℓ. Perturb the maximally mixed joint matrix by a Hermitian matrix in both partial-trace kernels. Over perturbations of Hilbert–Schmidt norm at most R ≥ 0 and all unit vectors, the least quadratic form is 1/(kℓ) − R√(1 − 1/k²). It is attained at perturbation norm R.

Project the unit rank-one projector onto the correlation kernel by subtracting each marginal tensored with the other normalized identity and adding the joint normalized identity. For a kernel perturbation, the real trace pairing with this projection is the unit quadratic form. The coefficient matrix gives equal marginal purities by rectangular trace cyclicity. The resulting squared projection norm is maximized at 1 − 1/k² by a unit vector supported on matched basis labels. Scaling the negative projection gives the attaining perturbation.

Gurvits and Barnum, Physical Review A 66, 062311, give the ambient Frobenius-ball comparison. The exact rectangular constant here uses both marginal constraints.

**Theorem 1.2 (The closed positivity ball).**

$$\operatorname{BallPSD}(R)\quad\Leftrightarrow\quad R\le r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.closed_ball_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 2 ≤ k ≤ ℓ and R ≥ 0, every centered perturbation in the correlation kernel of norm at most R is positive semidefinite exactly when R is at most the displayed radius.

**Theorem 1.3 (The sharp obstruction).**

$$\exists X, v,\quad \left\lVert X \right\rVert_{HS}=R\quad\land\quad \langle v,(c+X)v\rangle< 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.larger_ball_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 2 ≤ k ≤ ℓ and R > r, the perturbation X belongs to V and the vector v is unit. Its negative quadratic form witnesses that c + X fails positive semidefiniteness.

**Theorem 1.4 (The open positivity ball).**

$$\left\lVert X \right\rVert_{HS}< r\quad\Rightarrow\quad c+X> 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.open_ball_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 2 and ℓ positive, a correlation perturbation of norm strictly below the stated bound gives a positive definite matrix.

**Theorem 1.5 (The scalar-factor kernel).**

$$X\in V\quad\Leftrightarrow\quad X=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.scalar_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a one-dimensional first factor the left partial trace retains the entire matrix under the canonical identification. The correlation kernel is exactly zero.

**Theorem 1.6 (The scalar-factor ball).**

$$\forall R,\quad \operatorname{BallPSD}(R)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.scalar_ball` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a one-dimensional first factor, the positive semidefiniteness assertion holds for every real R. For R ≥ 0 the relative ball consists exactly of the center.

**Theorem 1.7 (The radius in local dimensions).**

$$r=\frac{1}{\ell\sqrt{k^{2}-1}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.radius_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 2 and ℓ positive, the radius parameter equals 1/(ℓ√(k² − 1)).

**Theorem 1.8 (The closest singular states).**

$$\operatorname{det}(c+X)=0\quad\Leftrightarrow\quad\exists v,\quad A=\frac{I_{k}}{k}\quad\land\quad X=-\frac{Q_{v}}{k\ell b}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.singular_iff_contact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 2 and ℓ positive, take X in V with norm at most r. Here v is a unit vector, A its first marginal, Qᵥ its rank-one projector projected onto V, and b = 1 − 1/k².

**Theorem 1.9 (Attainment at a singular state).**

$$\exists X,\quad X\in V\quad\land\quad \left\lVert X \right\rVert_{HS}=r\quad\land\quad c+X\ge 0\quad\land\quad \operatorname{det}(c+X)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.closest_singular_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 2 ≤ k ≤ ℓ a perturbation of norm equal to the sharp radius gives a singular positive semidefinite matrix with both maximally mixed marginals and trace norm one.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.closed_ball_iff`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.closest_singular_exists`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.exact_quadratic`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.larger_ball_witness`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.open_ball_posDef`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.radius_formula`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.scalar_ball`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.scalar_factor`
- Truth anchor: `D5/S3/Quantum/Entanglement/Marginals/FixedMarginalInradius.singular_iff_contact`
- Dependency: [D5/S3/Quantum/Foundation/FiniteTraceDistance](../../Foundation/FiniteTraceDistance.md)
- Dependency: [D5/S3/Quantum/GNSMatrix](../../GNSMatrix.md)
- Dependency: [D5/S3/Quantum/Information/PartialTraceMutualInformation](../../Information/PartialTraceMutualInformation.md)
- Dependency: [D5/S3/Resource/SeparableConeResidualWitness](../../../Resource/SeparableConeResidualWitness.md)
