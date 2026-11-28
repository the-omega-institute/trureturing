# Four-resolvent expansion on the real axis

## Abstract

Absolutely convergent four-resolvent expansion and weighted real-shift bounds in physical occupation coordinates.

For the exponent-three setting of Wu, arXiv:2610.33686v1, Remark 3.15, equation (3.54), use the four occupation states of one cold signed CAR mode and one tracial spectator. In cold-first block order, put S = diag(tI,I) and Mₜ(X) = √S X √S for t > 0. Write Rₕ = (Mₜ(I+H)+sI)⁻¹ and R₀ = (S+sI)⁻¹ for a nonnegative real shift s. Matrix norms are operator norms and traces are ordinary traces. <https://arxiv.org/html/2610.33686v1#S3.E54>

**Definition 1.1 (Four perturbed resolvents).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.perturbedWord`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.perturbedWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For an ordered triple X = (X₀,X₁,X₂) of occupation matrices, Pₕ(X) is Rₕ Mₜ(X₀) Rₕ Mₜ(X₁) Rₕ Mₜ(X₂) Rₕ.

**Definition 1.2 (Signed term at a placement).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.signedWord`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.signedWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For a placement r = (r₀,r₁,r₂,r₃) of nonnegative insertion counts, put |r| = r₀+r₁+r₂+r₃ and L(j) = R₀(Mₜ(H)R₀)^j. The term is (−1)^|r| L(r₀) Mₜ(X₀) L(r₁) Mₜ(X₁) L(r₂) Mₜ(X₂) L(r₃). The placement (0,0,0,0) gives P₀(X).

**Theorem 1.3 (Absolute convergence on four indices).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.hasSum_signedWord`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.hasSum_signedWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For every t > 0, s ≥ 0, complex occupation matrix H with ‖H‖ₒₚ < 1, and arbitrary ordered triple X of complex occupation matrices, the signed terms sum to Pₕ(X) over ℕ⁴ and their operator norms are summable. With D = (S+sI)¹ᐟ², the normalized perturbation D⁻¹ Mₜ(H) D⁻¹ has operator norm at most ‖H‖ₒₚ, so each inverse admits a Neumann series.

**Theorem 1.4 (The three mixed insertion orders).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.orderedThird_eq_sum_perturbedWord`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.orderedThird_eq_sum_perturbedWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

At A = Mₜ(I+H), the ordered resolvent sum with one Mₜ(K) and two Mₜ(Y) is the sum of Pₕ(X) over the three placements of K among two copies of Y. The identity holds for all real t and s and all complex occupation matrices H, K and Y, with the Lean matrix inverse convention.

**Theorem 1.5 (Trace in four reindexed coordinates).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.trace_reindex_perturbedWord`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.trace_reindex_perturbedWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For any relabeling of the occupation states by Fin 4, all real t and s, and arbitrary complex occupation matrices H and X₀,X₁,X₂, the word with each sandwiched matrix relabeled has the same trace as Pₕ(X).

**Theorem 1.6 (Small shifts and the large-shift remainder).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.norm_trace_perturbedWord_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.norm_trace_perturbedWord_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For 0 < t ≤ 1, s ≥ 0, and 2‖H‖ₒₚ < 1, take arbitrary complex occupation matrices H, K and Y and any ordering X with K in one slot and Y in the other two. Put G = (1−2‖H‖ₒₚ)⁻⁴ and W = 16 Wₜ(Y) ‖K‖ₒₚ. Then s³ |Tr Pₕ(X)| ≤ WG/(s+t) for s ≤ 1, and s³ |Tr Pₕ(X)−Tr P₀(X)| ≤ W(G−1)/s² for s ≥ 1. Here Wₜ(Y) = t³ ‖Y₀₀‖HS² + t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS², using Hilbert–Schmidt norms on the cold blocks.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.hasSum_signedWord`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.norm_trace_perturbedWord_bounds`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.orderedThird_eq_sum_perturbedWord`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.perturbedWord`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.signedWord`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealResolventExpansion.trace_reindex_perturbedWord`
- Dependency: [D5/S3/Quantum/Divergence/ConditionalHockeyStickOrthogonalReduction](../Divergence/ConditionalHockeyStickOrthogonalReduction.md)
- Dependency: [D5/S3/Quantum/Semigroups/WuRealResolventDifferentiation](WuRealResolventDifferentiation.md)
