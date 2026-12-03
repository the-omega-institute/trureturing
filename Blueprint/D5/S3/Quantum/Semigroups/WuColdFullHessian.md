# Uniform variation of the full cold deficit Hessian

## Abstract

Uniform weighted variation of Wu's full cold cubic deficit Hessian.

Use the four occupation states of one cold signed CAR mode and one tracial spectator in Wu, arXiv:2610.33686v1, equation (3.54). Here t is the inverse cold ratio, Mₜ(X) = diag(√t I,I) X diag(√t I,I) in cold-first order, and ‖·‖ is the operator norm. For Hermitian Y, Wₜ(Y) is t³ ‖Y₀₀‖HS² + t ‖Y₀₁‖HS² + ‖Y₁₁‖HS².

**Definition 1.1 (Relative Gibbs deficit).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficit`

*Formalization.* `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

The deficit is Wu's exponent-three operator deficit evaluated on the root Mₜ(I+H) with ratios 1/t and 1.

**Definition 1.2 (Directional deficit Hessian).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficitHessian`

*Formalization.* `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficitHessian` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

The Hessian is the second real derivative at zero of the deficit at H+yY.

**Theorem 1.3 (Weighted full Hessian variation).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficitHessian_variation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficitHessian_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For every 0 < t ≤ 1/32 and Hermitian H,Y with ‖H‖ ≤ 1/16, the magnitude of the Hessian variation between H and zero is at most 1,799,952 ‖H‖ Wₜ(Y). The coefficient is the sum of the cubic, spectral-log, and mass-log coefficients 2,000, 784, and 1,797,168.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficit`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficitHessian`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdFullHessian.deficitHessian_variation`
- Dependency: [D5/S3/Quantum/Semigroups/WuColdLogHessianBound](WuColdLogHessianBound.md)
- Dependency: [D5/S3/Quantum/Semigroups/WuColdMassHessian](WuColdMassHessian.md)
- Dependency: [D5/S3/Quantum/Semigroups/WuColdTransverseBase](WuColdTransverseBase.md)
