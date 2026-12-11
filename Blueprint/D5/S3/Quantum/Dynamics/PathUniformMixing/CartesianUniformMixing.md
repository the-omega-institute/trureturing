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

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.powerTwo_primeSquare_native_uniform_mixing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing.powerTwo_primeSquare_native_uniform_mixing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a ≥ 2 and p an odd prime, let N = 2^a−1 and M = p²−1. There is one law on distinct strictly positive times with positive weights of total one and support at most (1+⌊N²/4⌋)(1+⌊M²/4⌋). For every pair of ordered mode pairs, the weighted common-time product of their gap cosines equals the product of their path targets. The same law gives average squared modulus 1/(NM) for every entry of the exponential of i times time times the native adjacency.

`D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit` supplies density in the product of the left full torus and the right folded torus. The left stretched law uses Kang’s sampled ramp. The right uses the block-constrained finite stretched law at p². Mixing each with its zero-mean Haar law gives full-support marginal probabilities. Their product barycenter transfers to the common positive-time orbit. The joint family follows from this common-orbit construction.

On the left, write N = 2h+1. Swapping the two labels and simultaneously reflecting them preserve the gap cosine and its target. The strictly ordered off-diagonal pairs on or below the reflection diagonal have h(h+1) representatives. On the right, signed even modes encode differences in the upper triangle and sums in the lower triangle including the diagonal, using (M/2)² coordinates. Unit diagonal moments restore the cases of coincident mode labels. The product bound follows from these two counts.

For P₇ × P₈, the right modulus is 9, the setting of Viren’s §7. There are 12 left and 16 right coordinates, giving a bound of 221 times. The cosine gaps between one-based modes 1 and 3 on each path have targets −1/7 and −1/8. Their cross moment is exactly 1/56, also the average of every native entry. [Viren, §7](https://arxiv.org/html/2612.12347v1#S7)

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
