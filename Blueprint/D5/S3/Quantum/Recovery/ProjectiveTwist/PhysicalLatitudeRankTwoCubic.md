# An actual rank-two companion achieves a cubic upper bound near balance

## Abstract

An actual rank-two companion achieves a cubic upper bound near balance

**Theorem 1.1 (A parity-paired two-spinor Gram realizes the cubic upper envelope).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.rank_two_cubic_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.rank_two_cubic_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two spinors carry even and odd Fourier modes respectively. Their same-parity off-diagonal products cancel in each physical vector norm, and only two cubic-sized cross terms survive in the calibrated matrix. Exact diagonal margins prove positivity without averaging. On the lower-latitude side the threshold is at most one half plus twelve times the cubed imbalance.

**Theorem 1.2 (A tuned two-spinor companion cuts the near-balance cubic coefficient to one half).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.rank_two_half_cubic_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.rank_two_half_cubic_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cubic shifts of the two Fourier weights sharpen the real positivity margins for imbalance at most one over 4096. This is an explicit feasible witness, not a characterization of the optimizer or of the full resource-recovery problem.

**Theorem 1.3 (An explicit near-balance quartic path has positive Schur margins).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.actual_phase_conjugate_quadratic_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.actual_phase_conjugate_quadratic_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational polynomial certificate proves the phase-conjugated real quadratic form is positive up to imbalance 1/256. The actual Fourier identification and the balance endpoint are written, not part of this Lean endpoint.

**Theorem 1.4 (The exact quartic witness is feasible in the original complex chart).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.physical_quartic_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.physical_quartic_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual complex spinors have the right unit diagonals and Fourier phases. The calibrated Gram positivity is native on arbitrary complex vectors, including the balanced endpoint. This is a feasible upper bound on the stipulated latitude, not an optimal quartic coefficient.

**Theorem 1.5 (The exact exceptional-mass scalar envelope is bounded below).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.quartic_rolling_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.quartic_rolling_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The high minor jet and the scalar lower bound are native. Uniform localization and the extraction of the limiting spinor parameters from the original model are the written portion; the scalar optimum is not claimed sharp for the original chart.

**Theorem 1.6 (The two low rows force the localized quartic bound to be nonnegative).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.nonnegative_quartic_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.nonnegative_quartic_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex two-row cancellation and scalar lower implication are native. Localization for arbitrary feasible companions and the matching small-parameter Schur assembly are written; the full RT problem remains open.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.actual_phase_conjugate_quadratic_nonneg`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.nonnegative_quartic_limit`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.physical_quartic_feasible`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.quartic_rolling_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.rank_two_cubic_feasible`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic.rank_two_half_cubic_feasible`
