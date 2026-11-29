# Weighted resolvent words on the positive real axis

## Abstract

Weighted real-shift bounds for physical resolvent words and a paired cubic tail estimate.

In the cubic setting of Wu’s equation (3.54), group the physical occupation basis for one cold signed CAR mode and one tracial spectator by cold index. Set t = exp(−β/3), S = diag(tI,I) and Mₜ(X) = √S X √S. Use ordinary traces and write Wₜ(Y) = t³ ‖Y₀₀‖HS² + t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS², with Hilbert–Schmidt norms on the blocks. <https://arxiv.org/html/2610.33686v1#S3.E54>

**Definition 1.1 (Ordered real resolvent word).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.realResolventWord`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.realResolventWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

With R = (sI+Mₜ(I))⁻¹ for a real shift s, the word is R Mₜ(A₀) R ⋯ Mₜ(Aₙ₋₁) R. It contains n complex matrix insertions and n+1 resolvents.

**Theorem 1.2 (Single weighted cycle).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.weighted_cycle_trace_individual_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.weighted_cycle_trace_individual_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For n ≥ 3 and 0 ≤ t ≤ 1, mark any two distinct positions a and b and put the same complex matrix Y in both. The absolute spectator block trace of a cycle, weighted by t to the number of positions with cold index 0, is at most 2 Wₜ(Y) P, where P is the product of the individual operator norms of the complex insertions in the unmarked slots.

For n ≥ 3 and 0 < t ≤ 1, the whole-word bounds for the same two marked positions sum over 2ⁿ cold-label cycles, with a factor of two per cycle from the spectator trace. For a Hermitian application, Y and all unmarked insertions may be arbitrary Hermitian matrices, including a single repeated center increment H. The two crossing block norms of Hermitian Y agree.

**Theorem 1.3 (Small real shifts).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.norm_trace_realResolventWord_small`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.norm_trace_realResolventWord_small` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For 0 ≤ s ≤ 1, s³ times the norm of the whole-word trace is at most 2^(n+1) Wₜ(Y) P/(s+t).

**Theorem 1.4 (Large real shifts).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.norm_trace_realResolventWord_large`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.norm_trace_realResolventWord_large` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For s ≥ 1, s³ times the norm of the whole-word trace is at most 2^(n+1) s^(2−n) Wₜ(Y) P.

**Theorem 1.5 (Paired cubic cancellation).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.abs_pairedCubicScalar_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.abs_pairedCubicScalar_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For s ≥ 1 and any four real aᵢ ∈ [0,1], the absolute difference between (s+1)⁻¹ and s³ ∏ᵢ(s+aᵢ)⁻¹ is at most 4/s². This is the scalar pairing for the four resolvents of a cubic cycle after extracting its sandwich power.

The integrated second directional derivative theorem for the cubic matrix-log trace remains to be proved.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.abs_pairedCubicScalar_le`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.norm_trace_realResolventWord_large`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.norm_trace_realResolventWord_small`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.realResolventWord`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.weighted_cycle_trace_individual_le`
- Dependency: [D5/S3/Quantum/Semigroups/WuClosedResolventCycles](WuClosedResolventCycles.md)
