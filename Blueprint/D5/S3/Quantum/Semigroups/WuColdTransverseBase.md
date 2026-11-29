# Transverse Hessian at the cold Gibbs base

## Abstract

A uniform weighted transverse deficit Hessian lower bound at the cold Gibbs base.

Use the four occupation states of one cold signed CAR mode and one tracial spectator in Wu, arXiv:2610.33686v1, equation (3.54). Here t is the inverse cold ratio, Mₜ(X) = diag(√t I,I) X diag(√t I,I) in cold-first order, and ‖·‖ is the operator norm. For Hermitian Y, Wₜ(Y) is t³ ‖Y₀₀‖HS² + t ‖Y₀₁‖HS² + ‖Y₁₁‖HS².

**Theorem 1.1 (Second derivative of the physical deficit).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdTransverseBase.hasDerivAt_operatorDeficit_transverse_base`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuColdTransverseBase.hasDerivAt_operatorDeficit_transverse_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For t > 0 and a Hermitian direction Y with zero same-spectator entries, the actual deficit on the relative line I+bY has second derivative at zero equal to twice the energy quadratic coefficient minus twice the coefficient-scaled entropy quadratic coefficient.

**Theorem 1.2 (Weighted transverse deficit curvature).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdTransverseBase.transverse_base_deficit_hessian_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuColdTransverseBase.transverse_base_deficit_hessian_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For 0 < t ≤ 1/32 and a Hermitian Y in the kernel of spectator occupation pinching, the second derivative at zero is at least (9/4) Wₜ(Y). The CFC logarithm uses the integrated pair kernel, including coincident levels.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdTransverseBase.hasDerivAt_operatorDeficit_transverse_base`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdTransverseBase.transverse_base_deficit_hessian_lower_bound`
- Dependency: [D5/S3/Quantum/Semigroups/WuRealResolventDifferentiation](WuRealResolventDifferentiation.md)
- Dependency: [D5/S3/Quantum/Semigroups/WuUniformGibbsWeightedCubic](WuUniformGibbsWeightedCubic.md)
