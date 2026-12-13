# Averaging the Cauchy phase field under modulation

## Abstract

Averaging the Cauchy phase field under modulation

**Theorem 1.1 (Modulation adds its frequency to a unit-cell rank-one projection).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_rankOne`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_rankOne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Multiplication by the phase exponential shifts the unit wave. Conjugating the resulting rank-one operator applies the same shift to both vectors.

**Theorem 1.2 (Modulation preserves the full trace norm).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The physical unit-cell modulation is an isometry. The trace-norm sandwich identity applies to the entire trace-class space.

**Theorem 1.3 (Modulation is jointly continuous in frequency and trace-class input).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_continuous`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_continuous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The operator-norm Lipschitz estimate for unit-cell modulations controls the two terms from changing the left and right factors. The isometry controls a change of the trace-class input.

**Theorem 1.4 (The translated modulated field is integrable on the product probability space).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulatedPhaseSample_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulatedPhaseSample_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Phase translation preserves the normalized Haar measure at each frequency. Modulation leaves the trace norm equal to the norm of the unmodulated field at that translated phase.

**Theorem 1.5 (Probability averaging contracts the phase-averaged trace norm).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_norm_le_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_norm_le_profile` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The norm of a Bochner integral is at most the integral of the norm. Fubini, the modulation isometry, and translation invariance then recover the original phase mean. The argument applies to any probability distribution of frequencies.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulatedPhaseSample_integrable`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_continuous`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_norm`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.modulation_rankOne`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging.phaseAverage_norm_le_profile`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase](CauchyCellPhase.md)
