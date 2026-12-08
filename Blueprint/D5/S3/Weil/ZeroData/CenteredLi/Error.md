# Counting-error Fourier amplitudes

## Abstract

Two explicit amplitudes control the derivative of the paired zero kernel.

**Theorem 1.1 (Measurable mainTerm).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_mainTerm`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_mainTerm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The logarithmic smooth zero-count main term is measurable on the real line.

**Theorem 1.2 (Measurable error).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_error`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive-ordinate spectrum S, the discrepancy between its inclusive count and the smooth main term is measurable.

**Definition 1.3 (DiscrepancyAmplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancyAmplitude`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancyAmplitude` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S and real t, the first discrepancy amplitude is E(S,t) times -i times a(t)^2.

**Definition 1.4 (PhaseAmplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.phaseAmplitude`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Error.phaseAmplitude` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S and real t, the second discrepancy amplitude is E(S,t)i(-1/D(t))a(t).

**Theorem 1.5 (Measurable discrepancyAmplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_discrepancyAmplitude`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_discrepancyAmplitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S the first discrepancy amplitude is measurable.

**Theorem 1.6 (Measurable phaseAmplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_phaseAmplitude`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_phaseAmplitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S the second discrepancy amplitude is measurable.

**Theorem 1.7 (DiscrepancyAmplitude weighted sq).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancyAmplitude_weighted_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancyAmplitude_weighted_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real t, D(t) times the squared norm of the first discrepancy amplitude equals E(S,t) squared divided by D(t).

**Theorem 1.8 (PhaseAmplitude weighted sq).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.phaseAmplitude_weighted_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.phaseAmplitude_weighted_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real t, D(t) times the squared norm of the second discrepancy amplitude equals E(S,t) squared divided by D(t) squared.

**Theorem 1.9 (Norm discrepancyAmplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.norm_discrepancyAmplitude`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.norm_discrepancyAmplitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real t, the norm of the first discrepancy amplitude equals the absolute counting error divided by D(t).

**Theorem 1.10 (Norm phaseAmplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.norm_phaseAmplitude`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.norm_phaseAmplitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real t, the norm of the second discrepancy amplitude equals the absolute counting error divided by D(t)sqrt(D(t)).

**Theorem 1.11 (Kernel fourier derivative).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.kernel_fourier_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.kernel_fourier_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n and real t, Kprime(n,t)=2 Re((-i times a(t)^2)q(t)^n+n i(-1/D(t))a(t)q(t)^n).

**Theorem 1.12 (Error mul kernel fourier derivative).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.error_mul_kernel_fourier_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.error_mul_kernel_fourier_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, natural n and real t, E(S,t)Kprime(n,t)=2 Re(F(S,t)q(t)^n)+2n Re(G(S,t)q(t)^n), where F and G are the first and second discrepancy amplitudes.

**Theorem 1.13 (Remainder eq two integrals).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.remainder_eq_two_integrals`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.remainder_eq_two_integrals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, real U and natural n, assume that F(S,t)q(t)^n and G(S,t)q(t)^n are integrable on (U,infinity). Then R(S,U,n)=-E(S,U)K(n,U)-2 Re integral_(U,infinity) F(S,t)q(t)^n dt-2n Re integral_(U,infinity) G(S,t)q(t)^n dt.

**Theorem 1.14 (Logarithmic error eventually power bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.logarithmic_error_eventually_power_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.logarithmic_error_eventually_power_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum and D>=0. An eventual absolute counting-error bound D log(t+2) squared implies the eventual bound 4D t to the one-eighth power.

**Theorem 1.15 (Discrepancy weight power bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_power_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_power_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, C>=0 and t>0 with absolute counting error at most C t to the one-eighth power, E(S,t) squared divided by D(t) is at most C squared times t to the minus-seven-fourths power.

**Theorem 1.16 (Phase weight power bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_power_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_power_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, C>=0 and t>0 with absolute counting error at most C t to the one-eighth power, E(S,t) squared divided by D(t) squared is at most C squared times t to the minus-fifteen-fourths power.

**Theorem 1.17 (Discrepancy weight integrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, C>=0 and U>0. If the absolute counting error is at most C t to the one-eighth power for every t>U, then E(S,t) squared divided by D(t) is integrable on (U,infinity).

**Theorem 1.18 (Phase weight integrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, C>=0 and U>0. If the absolute counting error is at most C t to the one-eighth power for every t>U, then E(S,t) squared divided by D(t) squared is integrable on (U,infinity).

**Theorem 1.19 (Discrepancy weight integral bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_integral_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_integral_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, C>=0 and U>0. Under the absolute counting-error bound C t to the one-eighth power for every t>U, the integral of E(S,t) squared divided by D(t) over t>U is at most (4C squared/3) U to the minus-three-fourths power.

**Theorem 1.20 (Phase weight integral bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_integral_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_integral_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, C>=0 and U>0. Under the absolute counting-error bound C t to the one-eighth power for every t>U, the integral of E(S,t) squared divided by D(t) squared over t>U is at most (4C squared/11) U to the minus-eleven-fourths power.

**Theorem 1.21 (Discrepancy amplitude integrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_amplitude_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_amplitude_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, C>=0 and U>0. Under the absolute counting-error bound C t to the one-eighth power for every t>U, F(S,t)q(t)^n is integrable over t>U for every natural n.

**Theorem 1.22 (Phase amplitude integrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_amplitude_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_amplitude_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, C>=0 and U>0. Under the absolute counting-error bound C t to the one-eighth power for every t>U, G(S,t)q(t)^n is integrable over t>U for every natural n.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancyAmplitude`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancyAmplitude_weighted_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_amplitude_integrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_integrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_integral_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.discrepancy_weight_power_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.error_mul_kernel_fourier_derivative`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.kernel_fourier_derivative`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.logarithmic_error_eventually_power_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_discrepancyAmplitude`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_error`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_mainTerm`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.measurable_phaseAmplitude`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.norm_discrepancyAmplitude`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.norm_phaseAmplitude`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.phaseAmplitude`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.phaseAmplitude_weighted_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_amplitude_integrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_integrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_integral_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.phase_weight_power_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Error.remainder_eq_two_integrals`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Density](Density.md)
