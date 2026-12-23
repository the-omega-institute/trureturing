# Repeated returns on a shared hidden ray

## Abstract

Repeated returns on a shared hidden ray

**Theorem 1.1 (The quadratic agreement difference).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.agreement_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.agreement_gap` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

For fresh gate histories on a shared uniform ray, the change in agreement is the difference of the two averages of the conditional agreement probabilities.

**Theorem 1.2 (Physical sign and monotonicity of the agreement difference).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.agreement_gap_increases`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.agreement_gap_increases` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

The agreement difference increases strictly with sign correlation and is negative at every admissible correlation.

**Theorem 1.3 (Finite minimax decision with two return bits).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.minimax_experiment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.minimax_experiment` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

Guess depth two when the bits differ. Its worst-case success occurs at correlation one, where the same rule is the unique maximizer among all randomized decisions.

**Theorem 1.4 (Equal single-return means).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.mean_at_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.mean_at_cancellation` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

The two return rates each average to one quarter over the uniform ray at the cancellation correlation.

**Theorem 1.5 (Minimax decision from one return).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.single_return_minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.single_return_minimax` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

Depth guessing from one anonymous return guarantees success one half. Every randomized decoder has that success at the cancellation correlation.

**Theorem 1.6 (The difference of the shared-ray second moments).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.shared_pair_second_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.shared_pair_second_moment` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

The exact negative second-moment difference gives the change in the probability that both reports return at the cancellation correlation.

**Theorem 1.7 (Independent redraw gives the same finite law).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.redraw_equal_at_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.redraw_equal_at_cancellation` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

At the cancellation correlation every finite string of reports has the same probability at both depths when each trial independently redraws the preparation.

**Theorem 1.8 (The minimum cross-depth conditional separation).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.separation_is_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.separation_is_minimum` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

The two finite sets of conditional return rates at cancellation have a strictly positive minimum separation, attained on the third coordinate ray at both depths.

**Theorem 1.9 (The conditional rates lie in the unit interval).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.physical_rates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.physical_rates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational table gives valid one-step rates and two-step endpoint rates. Affine dependence gives valid rates throughout the admissible correlation interval.

**Theorem 1.10 (Uniform conditional error with repeated preparations).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.repeated_error_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.repeated_error_le` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

Comparing the empirical return fraction with both finite rate sets identifies the depth with conditional error at most one over the sample count times the squared separation, for every ray.

**Theorem 1.11 (The repeated-test error tends to zero).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.repeated_error_tends_to_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.repeated_error_tends_to_zero` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, repeated returns on a shared hidden ray*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/3d448f49132fed0c62eae847b96f65c4cca660e2/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/shared-preparation.md?plain=1#L3-L24>.

*Commentary.*

At either depth and any fixed shared ray, the error probability of nearest-rate classification tends to zero as the number of conditionally independent preparations grows.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.agreement_gap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.agreement_gap_increases`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.mean_at_cancellation`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.minimax_experiment`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.physical_rates`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.redraw_equal_at_cancellation`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.repeated_error_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.repeated_error_tends_to_zero`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.separation_is_minimum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.shared_pair_second_moment`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns.single_return_minimax`
- Dependency: [D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns](ReflectionMemoryReturns.md)
