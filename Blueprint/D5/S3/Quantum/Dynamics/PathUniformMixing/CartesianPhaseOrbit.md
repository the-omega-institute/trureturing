# The common positive-time phase closure

## Abstract

The joint positive-time closure is the product of the positive-mode torus and the folded phase torus.

**Theorem 1.1 (Product of the marginal closures).**

$$\begin{aligned}a, p \in \mathbb{N},\quad \operatorname{Prime}\left(p\right) \land \operatorname{Odd}\left(p\right)\\\operatorname{L}\left(t, i\right) = \operatorname{expCircle}\left(\operatorname{positiveFrequency}\left(2^{a}, i\right) t\right),\quad \operatorname{R}\left(t\right) = \operatorname{phaseOrbit}\left(p^{2}, t\right)\\\longrightarrow \operatorname{closure}\left(\{(\operatorname{L}\left(t\right), \operatorname{R}\left(t\right)) \mid t \in \mathbb{R}, t > 0\}\right) = \operatorname{closure}\left(\{\operatorname{L}\left(t\right) \mid t \in \mathbb{R}, t > 0\}\right) \times \operatorname{closure}\left(\{\operatorname{R}\left(t\right) \mid t \in \mathbb{R}, t > 0\}\right)\\\land \operatorname{closure}\left(\{(\operatorname{L}\left(t\right), \operatorname{R}\left(t\right)) \mid t \in \mathbb{R}, t > 0\}\right) = \mathbb{T}^{\operatorname{PositiveIndex}\left(2^{a}\right)} \times \operatorname{foldedPhaseTorus}\left(p^{2}, p\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a be a natural number and p an odd prime. The left orbit L uses positiveFrequency on PositiveIndex(2^a). The right orbit R is phaseOrbit(p²) on the signed even-mode index type. The circle exponential sends a real angle θ to exp(iθ), with i the imaginary unit. The orbit images in both equalities are restricted to the strictly positive real times, with one common time in each joint pair.

`D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.mixed_integer_relation_iff` splits the relations between the frequency lists. Each integer character trivial along the joint orbit is therefore trivial separately on the two marginal closures. The character description of a real phase orbit identifies the joint closure with their product. The left factor is a full torus and the right factor has product one in each nonzero folded residue block.

For p = 3, write θₗ = 2 cos(πl/9) for the one-based adjacency modes of P₈. The signed even-mode frequency at label j is βⱼ = θ₂ⱼ = 2 cos(2πj/9), for 1 ≤ j ≤ 4. In that order the frequencies are (θ₂, θ₄, −θ₃, −θ₁). Viren’s P₈ sign example uses θ₁ = θ₂ + θ₄, which gives β₁ + β₂ + β₄ = 0. The nonzero folded residue block is {1, 2, 4}. Label 3 has folded residue zero and frequency β₃ = −θ₃ = −1. [Viren, §7, P₈ sign example](https://arxiv.org/html/2612.12347v1#S7.p2.1)

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.mixed_integer_relation_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.closure_positive_joint_phaseOrbit`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation](CartesianCyclotomicSeparation.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer](PositiveOrbitTransfer.md)
