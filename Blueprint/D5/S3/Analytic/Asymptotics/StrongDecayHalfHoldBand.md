# Minimum phase radius for two strongly decayed returns

## Abstract

The strong-decay two-hold spectrum has an exact minimum phase radius.

**Theorem 1.1 (A center and two edges attain the strong-decay threshold).**

Lean statement: `D5/S3/Analytic/Asymptotics/StrongDecayHalfHoldBand.strong_decay_half_hold_band`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/StrongDecayHalfHoldBand.strong_decay_half_hold_band` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let s>0, 3s²≤1 and 0≤h≤π. A finite normalized probability spectrum on the phase interval [−h,h] with return probabilities s² and s⁴ at phase multipliers one and two requires cos h≤(s²+2s−1)/(2(1−s)). This inequality also suffices for a spectrum with at most three occupied slots.

For any supported phase θ, the cosine lies between cos h and one. The secant bounds its square and hence the real part of the second harmonic. The first and second return probabilities bound the real parts from above and below, respectively. At the threshold, placing the weights at the center and the two opposite edges gives first amplitude s and second amplitude −s².

At the minimum radius, equality forces these real amplitudes and zero imaginary parts for every matching spectrum. The weighted secant slack vanishes. Every occupied phase therefore has cosine one or the boundary cosine.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/StrongDecayHalfHoldBand.strong_decay_half_hold_band`
