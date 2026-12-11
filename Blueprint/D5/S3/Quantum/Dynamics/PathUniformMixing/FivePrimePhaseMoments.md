# Ambient density moments and the stretch bound

## Abstract

The ambient space draws one independent eleventh root at each of m slots, where m is a natural number. The stretch bound allows real m.

**Theorem 1.1 (Exact polynomial moments of the density).**

$$E\left(f\right) = Fzero\left(m\right) \land E\left(X f\right) = Fone\left(m\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments.ambient_density_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be the squared norm of the sum of the m roots and f be (X² − 9mX + 15m²)². Splitting off one root gives the recurrence for E[Xᵏ] up to degree five. In the product of the two binomial expansions, averaging the independent root leaves equal powers from the two factors, with coefficient choose(k,j)² multiplying the old moment of degree j.

The recurrence starts at the empty sum. Substitution of the six ambient moments into f and Xf gives F₀ and F₁.

**Theorem 1.2 (Positivity and the uniform stretch inequality).**

$$32 \leq m \Rightarrow (0 < Z\left(m\right) < 93 m^{4} \land \frac{36}{31} < \lambda\left(m\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments.normalizer_and_stretch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The correction contributes the constant C = 576(m−2)(m−7) to the density mass. For m at least 32, Z = F₀+C is positive and smaller than 93m⁴.

Expansion of (m+1)F₀−2F₁−(m−1)C gives 15m⁵ + (138m−1023)m³ + (6999m−14193)m + 8064. The terms beyond 15m⁵ are positive throughout the stated range. With denominator (m−1)Z smaller than 93m⁵, the stretch exceeds 1+15/93 = 36/31.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments.ambient_density_moments`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments.normalizer_and_stretch`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations](FivePrimePhaseRelations.md)
