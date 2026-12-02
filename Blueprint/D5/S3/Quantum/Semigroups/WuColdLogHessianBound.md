# Cold cubic trace-log Hessian

## Abstract

A uniform bound of 784 for the coefficient-scaled physical mixed CFC derivative and Hessian variation.

In the exponent-three setting of Wu, arXiv:2610.33686v1, Remark 3.15, equation (3.54), use complex matrices on the four occupation states of one cold signed CAR mode and one tracial spectator. Group by the cold index and set t = exp(−β/3), S = diag(tI,I), and Mₜ(X) = √S X √S. The trace is the ordinary matrix trace. <https://arxiv.org/html/2610.33686v1#S3.E54>

**Definition 1.1 (Physical cubic CFC trace logarithm).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.coldLog`

*Formalization.* `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.coldLog` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For A = Mₜ(I+H), Fₜ(H) is Re Tr(3 A³ log A), with log A given by the continuous functional calculus of the real logarithm (CFC.log). In real parameters k and y the physical matrix is Mₜ(I+H+kK+yY), so the directions in the sandwiched matrix are Mₜ(K) and Mₜ(Y).

**Definition 1.2 (Physical directional Hessian).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.coldLogHessian`

*Formalization.* `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.coldLogHessian` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

Qₜ(H,Y) is the second real derivative at y = 0 of y ↦ Fₜ(H+yY).

For r = 1/t in the cold range, Wu’s coefficient is α(r) = 3(r²−1)/(4(r²+r+1) log r). For Hermitian Y, Wₜ(Y) is t³ ‖Y₀₀‖HS² + t ‖Y₀₁‖HS² + ‖Y₁₁‖HS², where the two crossing block norms agree. The norms of the physical directions and center increment on the right of the bounds are operator norms in occupation coordinates.

**Theorem 1.3 (Mixed derivative with constant 784).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.mixed_derivative_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.mixed_derivative_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For every 0 < t ≤ 1/32, Hermitian occupation matrix H with ‖H‖ₒₚ ≤ 1/16, and arbitrary Hermitian occupation matrices K and Y, write d for the real derivative at k = 0 of k ↦ Qₜ(H+kK,Y). The theorem bounds α(1/t) |d| by 784 ‖K‖ₒₚ Wₜ(Y). Its proof establishes existence of d.

**Theorem 1.4 (Hessian variation from the cold base).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.hessian_variation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.hessian_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For every 0 < t ≤ 1/32 and Hermitian occupation matrices H and Y with ‖H‖ₒₚ ≤ 1/16, α(1/t) |Qₜ(H,Y)−Qₜ(0,Y)| ≤ 784 ‖H‖ₒₚ Wₜ(Y). Apply the derivative bound along uH for 0 ≤ u ≤ 1 with K = H.

Near (k,y) = (0,0) the physical plane has the positive matrix floor (7t/8)I. The real resolvent integral for the mixed derivative uses the weighted four-resolvent bounds for the three ordered K,Y,Y words, each counted twice. For s ≥ 1, pairing the degree-zero resolvent word with the cubic term gives an integrable s⁻² tail, as does the positive-degree remainder. Multiplication by α(1/t) bounds the small-shift logarithm uniformly in t.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.coldLog`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.coldLogHessian`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.hessian_variation`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdLogHessianBound.mixed_derivative_bound`
- Dependency: [D5/S3/Quantum/Semigroups/WuRealResolventExpansion](WuRealResolventExpansion.md)
