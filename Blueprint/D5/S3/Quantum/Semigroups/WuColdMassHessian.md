# Cold cubic mass-log Hessian

## Abstract

Uniform weighted Hessian variation for the cubic mass logarithm.

Use the four occupation states of one cold signed CAR mode and one tracial spectator in Wu, arXiv:2610.33686v1, equation (3.54). Here t is the inverse cold ratio, Mₜ(X) = diag(√t I,I) X diag(√t I,I) in cold-first order, and ‖·‖ is the operator norm. For Hermitian Y, Wₜ(Y) is t³ ‖Y₀₀‖HS² + t ‖Y₀₁‖HS² + ‖Y₁₁‖HS².

**Definition 1.1 (Cubic mass logarithm).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdMassHessian.massLog`

*Formalization.* `D5/S3/Quantum/Semigroups/WuColdMassHessian.massLog` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For the physical root A = Mₜ(I+H), put T = Re Tr(A³). The mass term is T log(T/2).

**Definition 1.2 (Directional mass-log Hessian).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdMassHessian.massLogHessian`

*Formalization.* `D5/S3/Quantum/Semigroups/WuColdMassHessian.massLogHessian` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

The Hessian is the second real derivative at zero on the line H+yY.

**Theorem 1.3 (Weighted mass-log mixed derivative).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdMassHessian.hasDerivAt_massLogHessian`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuColdMassHessian.hasDerivAt_massLogHessian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For 0 < t ≤ 1/32, Hermitian H with operator norm at most 1/16, and Hermitian K,Y, the derivative d along H+kK exists and α(1/t)|d| ≤ 1,797,168 ‖K‖ Wₜ(Y).

**Theorem 1.4 (Weighted mass-log Hessian variation).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdMassHessian.hessian_variation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuColdMassHessian.hessian_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

Under the same temperature and center bounds, for Hermitian H,Y the variation of the directional Hessian from zero, scaled by α(1/t), is at most 1,797,168 ‖H‖ Wₜ(Y).

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdMassHessian.hasDerivAt_massLogHessian`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdMassHessian.hessian_variation`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdMassHessian.massLog`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdMassHessian.massLogHessian`
- Dependency: [D5/S3/Quantum/Semigroups/WuRealResolventDifferentiation](WuRealResolventDifferentiation.md)
