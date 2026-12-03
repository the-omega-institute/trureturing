# Spectator pinching in the cold Gibbs neighborhood

## Abstract

A temperature-uniform weighted gain from spectator pinching in Wu's cold deficit.

Use Wu's cubic deficit with one cold signed CAR mode and one tracial spectator, arXiv:2610.33686v1, equation (3.54). In relative coordinates write Fₜ(H) for the actual operator deficit on the root Mₜ(I+H), with ratios 1/t and 1.

**Definition 1.1 (Spectator occupation pinching).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdPinchingLocalization.spectatorPinch`

*Formalization.* `D5/S3/Quantum/Semigroups/WuColdPinchingLocalization.spectatorPinch` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For an occupation matrix X, P(X) = (X + U X U*)/2. The diagonal unitary U has sign +1 on the first spectator occupation and −1 on the second.

**Theorem 1.2 (Uniform weighted gain).**

Lean statement: `D5/S3/Quantum/Semigroups/WuColdPinchingLocalization.pinching_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuColdPinchingLocalization.pinching_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For 0 < t ≤ 1/32 and Hermitian H with operator norm at most 1/4,000,000, Fₜ(H) ≥ Fₜ(P(H)) + (9/10) Wₜ(H−P(H)). The line from P(H) to H stays in the ball. The line deficit is even about P(H) by spectator sign conjugation, so its derivative vanishes there. The full Hessian estimate and the transverse base lower bound give curvature at least (9/5) Wₜ(H−P(H)) along the segment.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdPinchingLocalization.pinching_gain`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuColdPinchingLocalization.spectatorPinch`
- Dependency: [D5/S3/Quantum/Semigroups/WuColdFullHessian](WuColdFullHessian.md)
