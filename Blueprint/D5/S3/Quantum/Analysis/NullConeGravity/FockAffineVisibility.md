# Vacuum visibility of displaced Fock rotations

## Abstract

Two displaced Fock rotations give an explicit vacuum visibility for their group commutator.

**Theorem 1.1 (Weyl covariance and exact commutator visibility).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/FockAffineVisibility.covariance_and_visibility`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/FockAffineVisibility.covariance_and_visibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let R₁ and R₂ be commuting complex-linear isometric equivalences on the one-particle space with its chosen Hilbert basis. The Fock lift Γ(R) acts on coherent exponential vectors by sending the label x to Rx. It obeys Γ(R)W(z)=W(Rz)Γ(R).

For Uⱼ=W(−vⱼ)Γ(Rⱼ)W(vⱼ), the vacuum matrix coefficient of U₁U₂U₁⁻¹U₂⁻¹ has modulus exp(−‖z‖²/2), where z=(R₁−I)(R₂−I)(v₂−v₁). The proof compares the two orders U₁U₂ and U₂U₁. Their common rotation cancels, and the Weyl product law gives a phase of modulus one and the stated displacement.

The radiation experiment supplies the continuum one-particle multipliers and the physical limit. [Late radiation ordered readings](https://github.com/the-omega-institute/trureturing-experiments/pull/3109)

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/FockAffineVisibility.covariance_and_visibility`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/CCRFockWeyl](CCRFockWeyl.md)
