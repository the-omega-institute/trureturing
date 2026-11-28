# Weighted cubic forms for a cold CAR mode and a tracial spectator

## Abstract

Weighted cubic trace forms and directional estimates for a cold CAR mode.

In the exponent-three setting of Wu’s equation (3.54), write R = exp(β/3) and t = 1/R. Group the occupation basis by cold index and write X = [[A,B],[L,C]]. The relative sandwich is N = √S X √S with S = diag(tI,I). All traces are ordinary matrix traces. <https://arxiv.org/html/2610.33686v1#S3.E54>

**Theorem 1.1 (Directed CAR trace overlaps).**

Lean statement: `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.directed_overlaps`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.directed_overlaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For t > 0 and every complex X, the cold lowering jump is J = [[0,Z],[0,0]] with Z = diag(1,−1) on the spectator. Write γ = 9/[4(1+R³)] and g₀ = 9/[4(1+t³)]. The forward overlap γR² Re Tr(N² J N J*) equals g₀[t³ Re Tr(A² Z C Z) + t² Re Tr(B L Z C Z)]. The backward overlap γR Re Tr(N² J* N J) equals g₀[t³ Re Tr(C² Z A Z) + t⁴ Re Tr(L B Z A Z)]. The products B L and L B retain the order in which each jump visits the cold blocks.

**Theorem 1.2 (Exact centered second difference).**

Lean statement: `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.cubic_centered_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.cubic_centered_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For real t, c₀, q and s, write P for the cubic with parameters t, c₀ and q. For all complex matrices X and Y, the difference P(X+sY) + P(X−sY) − 2P(X) equals 2s² times the quadratic coefficient of the polynomial u ↦ P(X+uY). The coefficient sums the three ways to put Y into two slots of the trace form and X into the remaining slot.

**Theorem 1.3 (Weighted variation between two centers).**

Lean statement: `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.cubic_directional_quadratic_variation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.cubic_directional_quadratic_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For 0 ≤ t ≤ 1, |c₀| ≤ 3, |q| ≤ 3 and complex matrices X, H and Y, the absolute change in twice the quadratic coefficient in direction Y between centers X and X+H is at most 2000 ‖H‖ₒₚ Wₜ(Y). The weight Wₜ(Y) is t³ ‖Y₀₀‖HS² + t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS², where ‖·‖HS is the Hilbert–Schmidt norm.

In a closed cubic cycle, the sandwich gives one power of t for each visit to cold index 0. These powers bound the product of the two marked direction blocks. The directed cold overlaps use their explicit powers of t.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.cubic_centered_difference`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.cubic_directional_quadratic_variation`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuWeightedCubicForms.directed_overlaps`
- Dependency: [D5/S3/Quantum/Semigroups/WuTwoModeCliffordPluecker](WuTwoModeCliffordPluecker.md)
