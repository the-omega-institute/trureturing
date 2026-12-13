# Averaging the Cauchy phase field under modulation

## Abstract

Averaging the Cauchy phase field under modulation

**Theorem 1.1 (Modulation adds its frequency to a unit-cell rank-one projection).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_rankOne`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_rankOne` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Multiplication by the phase exponential shifts the unit wave. Conjugating the resulting rank-one operator applies the same shift to both vectors.

**Theorem 1.2 (Modulation preserves the full trace norm).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_norm` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The physical unit-cell modulation is an isometry. The trace-norm sandwich identity applies to the entire trace-class space.

**Theorem 1.3 (Frequency modulation is 1-Lipschitz in operator norm).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_lipschitz`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_lipschitz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Centering the phase on the unit cell leaves conjugation unchanged. Each operator factor then varies by at most half the frequency difference.

**Theorem 1.4 (Changing the frequency and input admits a joint trace-norm bound).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_joint_sub_norm_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_joint_sub_norm_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Changing the input costs its trace-norm distance by isometry. The frequency term uses the smaller input norm. The two isometries also cap the operator-norm difference at two.

**Theorem 1.5 (The modulated field is integrable for any finite frequency measure).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulatedPhaseSample_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulatedPhaseSample_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The written proof uses the exponential probability distribution. For a finite measure the shear preserves the whole product measure. Modulation leaves the norm equal to the norm of the field at the translated phase.

**Theorem 1.6 (The integrated sample norm equals mass times the phase mean).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_integral_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_integral_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Fubini and Haar invariance give the original phase mean at each frequency. Integrating that constant gives the finite-measure form of the written identity.

**Theorem 1.7 (Averaging bounds the phase mean by mass times the original mean).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_norm_le_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_norm_le_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The norm of a Bochner integral is at most the integral of the norm. The sample norm identity supplies the bound for a finite measure. For the exponential probability measure this recovers the contraction in the written proof.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulatedPhaseSample_integrable`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_joint_sub_norm_le`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_lipschitz`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_norm`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_rankOne`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_integral_norm`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_norm_le_profile`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase](CauchyCellPhase.md)
