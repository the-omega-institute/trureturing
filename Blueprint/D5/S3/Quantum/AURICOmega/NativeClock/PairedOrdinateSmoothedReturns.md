# Ordered limits of the paired zeta-clock returns

## Abstract

Ordered limits of the paired zeta-clock returns

**Theorem 1.1 (The two ordered return limits).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_return_limits`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_return_limits` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

Sample one positive zero with its multiplicity and choose its common reflection with probability one half. Given that signed ordinate, the base-two and base-three clocks draw their Fejér octant bins independently. The second gate uses a fresh sample. Multiply each return difference by the square of the count divided by the height. At a fixed Fejér degree, the height limit of the uniform twelve-ray difference is zero. The fixed-degree Bell limit is the sum of the six squared real marginal Landau polynomials divided by thirty-two. As the degree increases, the polynomial values converge to the marginal biases.

**Theorem 1.2 (A rational enclosure of the Bell limit).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_bell_limit_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_bell_limit_interval` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

The Bell coefficient lies in the closed interval from 0.0013035879373237332021875 to 0.0013035879373237332034375.

**Theorem 1.3 (Returns of one and two independently sampled gates).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_terminal_returns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_terminal_returns` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, paired zeta ordinates and independent-gate return spectra*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4cdc1987326fafd6c74a2d36c32432e095337b64/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/paired-ordinate-return-spectrum.md>.

*Commentary.*

A nonempty cutoff gives nonnegative weights of total mass one. With an empty cutoff the weights sum to zero. Give the unchanged label and its simultaneous reversal half the weight each, then draw independently for the second gate. The direct Bell and uniform twelve-ray expectations start at one sixteenth and one quarter. Their two-use differences are the measured return gaps. Applying the common reflection of the same gate instead returns the identity.

The critical-line phase calculation uses `D5/S3/Zeros/GRH.riemannHypothesis`.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_bell_limit_interval`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_return_limits`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns.signed_clock_terminal_returns`
- Truth anchor: `D5/S3/Zeros/GRH.riemannHypothesis`
- Dependency: [D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/Depolarization](PairedOrdinateSmoothedReturns/Depolarization.md)
