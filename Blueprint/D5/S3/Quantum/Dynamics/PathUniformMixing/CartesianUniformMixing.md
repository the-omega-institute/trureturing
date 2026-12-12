# Uniform average mixing on Cartesian path grids

## Abstract

A common positive-time law gives all ordered product cosine moments and uniform average mixing on the native grid.

**Definition 1.1 (Native Cartesian adjacency).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.cartesianPathAdjacency`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.cartesianPathAdjacency` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the vertex pairs of P_N and P_M, the complex adjacency matrix is A_N ⊗ I_M + I_N ⊗ A_M.

**Theorem 1.2 (Uniform mixing from the product moments).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.uniform_cartesian_average_of_product_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.uniform_cartesian_average_of_product_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

`D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.exp_kronecker_sum` factors the common-time propagator into the tensor product of its path propagators. Taking squared moduli gives the product of the two entry probabilities at that time, as in Kang’s Cartesian-product theorem. [Kang, Theorem S26](https://arxiv.org/html/2609.14463v1#Thmtheorem26)

Expand each path entry probability in its eigenprojectors and cosine gaps. If all ordered product moments equal the products of the prescribed path moments, the weighted double expansion factors into the two single-path target sums. These sums are 1/N and 1/M by the path projector identities.

**Theorem 1.3 (The power-of-two by odd prime-square family).**

$$\begin{aligned}a, p \in \mathbb{N},\quad 2 \leq a \land \operatorname{Prime}\left(p\right) \land \operatorname{Odd}\left(p\right)\\N = 2^{a} - 1,\quad M = p^{2} - 1\\\longrightarrow \exists k \in \mathbb{N}, \exists t, w: \operatorname{Fin}\left(k\right) \to \mathbb{R},\\\quad 1 \leq k \leq \left(1 + \left\lfloor\frac{N^{2}}{4}\right\rfloor\right) \cdot \left(1 + \left\lfloor\frac{M^{2}}{4}\right\rfloor\right) \land \operatorname{Injective}\left(t\right)\\\quad \land (\forall j \in \operatorname{Fin}\left(k\right), t_{j} > 0 \land w_{j} > 0) \land \sum_{j \in \operatorname{Fin}\left(k\right)} w_{j} = 1\\\quad \land (\forall r, s \in \operatorname{Fin}\left(N\right), c, d \in \operatorname{Fin}\left(M\right),\\\qquad \sum_{j \in \operatorname{Fin}\left(k\right)} w_{j} \operatorname{cos}\left((\left(\lambda_{N}\right)\left(r\right) - \left(\lambda_{N}\right)\left(s\right)) t_{j}\right) \operatorname{cos}\left((\left(\lambda_{M}\right)\left(c\right) - \left(\lambda_{M}\right)\left(d\right)) t_{j}\right) = \left(T_{N}\right)\left(r, s\right) \cdot \left(T_{M}\right)\left(c, d\right))\\\quad \land (\forall u, v \in \operatorname{Fin}\left(N\right) \times \operatorname{Fin}\left(M\right), \sum_{j \in \operatorname{Fin}\left(k\right)} w_{j} \left|(\exp( i t_{j} A_{N,M}))_{u,v}\right|^{2} = \frac{1}{N \cdot M})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.powerTwo_primeSquare_native_uniform_mixing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a ≥ 2 and p an odd prime, let N = 2^a−1 and M = p²−1. The same law on distinct strictly positive times gives both identities. The ordered mode pairs include coincident indices. For a path of size K, r in Fin K has zero-based index val(r), one-based mode label val(r)+1, and eigenvalue λ_K(r) = 2 cos(π(val(r)+1)/(K+1)). The target T_K is one on the diagonal, −1/K for distinct modes whose zero-based indices have the same parity, and zero for opposite parities. Comparing the one-based labels gives the same parity match. The matrix A is the native Cartesian adjacency cartesianPathAdjacency(N, M), and the last line takes the squared complex modulus of each vertex-pair entry.

This infinite family answers Viren’s fourth question in §7, which asks which other graph families admit uniform average mixing. [Viren, §7, fourth question](https://arxiv.org/html/2612.12347v1#S7.p3.1)

In Lean the declaration in this module is D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit.powerTwo_primeSquare_native_uniform_mixing.

`D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit` supplies density in the product of the left full torus and the right folded torus. The left stretched law uses Kang’s sampled ramp. The right uses the block-constrained finite stretched law at p². Mixing each with its zero-mean Haar law gives full-support marginal probabilities. Their product barycenter transfers to the common positive-time orbit. The joint family follows from this common-orbit construction.

On the left, write N = 2h+1. Swapping the two labels and simultaneously reflecting them preserve the gap cosine and its target. The strictly ordered off-diagonal pairs on or below the reflection diagonal have h(h+1) representatives. On the right, signed even modes encode differences in the upper triangle and sums in the lower triangle including the diagonal, using (M/2)² coordinates. Unit diagonal moments restore the cases of coincident mode labels. The product bound follows from these two counts.

For P₇ × P₈, the right modulus is 9. There are 12 left and 16 right coordinates, giving a bound of 221 times. The cosine gaps between one-based modes 1 and 3 on each path have targets −1/7 and −1/8. Their cross moment is exactly 1/56, also the average of every native entry.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.exp_kronecker_sum`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.cartesianPathAdjacency`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.powerTwo_primeSquare_native_uniform_mixing`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.uniform_cartesian_average_of_product_moments`
- Dependency: [D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer](../OrientedRegular/OrientedRegularTransfer.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit](CartesianPhaseOrbit.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime](CartesianPositiveTime.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw](PowerTwoPhaseLaw.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/ProjectorMixing](ProjectorMixing.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw](StretchedPhaseLaw.md)
