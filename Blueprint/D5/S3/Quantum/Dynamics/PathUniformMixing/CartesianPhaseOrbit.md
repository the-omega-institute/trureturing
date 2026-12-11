# The common positive-time phase closure

## Abstract

The joint positive-time closure is the product of the positive-mode torus and the folded phase torus.

**Theorem 1.1 (Product of the marginal closures).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a be a natural number and p an odd prime. Use the positive eigenvalues for the path of modulus 2^a and the signed even-mode eigenvalues for the path of modulus p². Follow both phase vectors at the same strictly positive real time.

`D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.mixed_integer_relation_iff` splits the relations between the frequency lists. Each integer character trivial along the joint orbit is therefore trivial separately on the two marginal closures. The character description of a real phase orbit identifies the joint closure with their product. The left factor is a full torus and the right factor has product one in each nonzero folded residue block.

At p = 3 the relation between one-based adjacency modes θ₁ = θ₂ + θ₄ gives the signed relation β₁ + β₂ + β₄ = 0. The folded block is {1, 2, 4} in signed even-mode indices, while label 3 has folded residue zero. [Viren, §7](https://arxiv.org/html/2612.12347v1#S7)

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.mixed_integer_relation_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation](CartesianCyclotomicSeparation.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer](PositiveOrbitTransfer.md)
