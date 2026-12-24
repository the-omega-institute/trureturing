# Exact rational and dual residuals in the original rank-two latitude

## Abstract

Exact rational and dual residuals in the original rank-two latitude

**Theorem 1.1 (The original quarter latitude admits an exact value below one half).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.quarter_latitude_below_half`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.quarter_latitude_below_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rational unit spinors and four positive LDL weights prove feasibility of 99/200 at b=1/4 for the literal calibrated source. This is a single point outside the near-balance interval, not an optimality theorem.

**Theorem 1.2 (The parity-sector cross entries preserve squared energy up to scale).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.cross_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.cross_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the normalized pair sum and difference basis, the two complex linear cross entries have total squared modulus equal to the input total times (1+s squared) squared.

**Theorem 1.3 (The competitive phase is constrained to one side).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.competitive_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.competitive_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive branch parameter s and a companion with t at most one half, the written Gram compression supplies the stated scalar inputs. At balance, every limiting competitive phase is in the closed right semicircle. The physical compression and limiting argument are written, not this Lean endpoint.

**Theorem 1.4 (Two Gram-sector estimates enforce a cubic deficit).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.cubic_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.cubic_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0<s<=1/3, the written original-matrix adapter gives t >= 1/2 - s^3(2-s)/(1-s)^2. Lean checks the scalar conclusion from the listed sector inequalities, not the adapter, nor sharpness or general RT.

**Theorem 1.5 (Both cross blocks cannot simultaneously saturate).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.unsaturated_cross`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.unsaturated_cross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The native conclusion uses a scalar squared-norm bound. The written application excludes a block-diagonal competitive rank-two companion for 0<s<=1/8 after ruling out a zero diagonal sector.

**Theorem 1.6 (Rank-two block reduction factors the diagonal defect as a squared norm).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.gram_schur`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.gram_schur` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This exact scalar identity is the numerator used in the written Gram and positive-semidefinite reduction.

**Theorem 1.7 (An imaginary same-sector entry extracts the mixed phase error).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.mixed_rank_real`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.mixed_rank_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the real-part cancellation used in the written competitive rank-two analysis.

**Theorem 1.8 (The plus-sector equation recovers the real phase numerator).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.phase_recovery`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.phase_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rank and compactness arguments are written. They restrict competitive limits to two points rather than an unrestricted semicircle.

**Theorem 1.9 (A quadratic error budget improves the deficit order).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.quadratic_close`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.quadratic_close` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This algebraic endpoint closes the scale inequalities in the written asymptotic lower bound for the original rank-two latitude. It does not certify the physical Gram supplier or prove general recovery.

**Theorem 1.10 (The scaled signed cofactors satisfy the literal stationary rows).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.signed_maximal_minors_scaled_stationary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.signed_maximal_minors_scaled_stationary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This fraction-free algebra does not infer chart coefficient expansions, Gram factors, or localization.

**Theorem 1.11 (Shifted leading minors certify a quadratic dual gap).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.dual_schur_sq_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.dual_schur_sq_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proof uses bounded entries, fixed positive first leading minors, and a quadratic determinant lower bound.

**Theorem 1.12 (The strict quartic exclusion and fifth-order localization force the half-witness).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.strict_basin_consume_localization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.strict_basin_consume_localization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Physical chart assembly and verification of the localization hypotheses are written separately.

**Theorem 1.13 (The original rational companion is feasible at 99/200 throughout a wider interval).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.wide_latitude_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.wide_latitude_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three exact polarized coefficient matrices give a positive decomposition for the actual four-site witness throughout the closed interval. This is an upper feasibility bound.

**Theorem 1.14 (The same companion is feasible at 618/1250 on a smaller interval).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.low_latitude_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.low_latitude_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The witness uses the same fixed Gram and smaller threshold. This does not claim optimality or the entire RT frontier.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.competitive_phase`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.cross_energy`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.cubic_deficit`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.dual_schur_sq_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.gram_schur`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.low_latitude_interval`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.mixed_rank_real`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.phase_recovery`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.quadratic_close`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.quarter_latitude_below_half`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.signed_maximal_minors_scaled_stationary`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.strict_basin_consume_localization`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.unsaturated_cross`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeHalfResidual.wide_latitude_interval`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic](PhysicalLatitudeRankTwoCubic.md)
