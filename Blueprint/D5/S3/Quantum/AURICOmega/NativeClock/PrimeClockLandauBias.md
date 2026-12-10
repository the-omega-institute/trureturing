# Landau bias of the two prime clocks

## Abstract

Landau bias of the two prime clocks

**Theorem 1.1 (Reflection of the smoothed octant shutter).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.octantShutter_reflect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.octantShutter_reflect` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, first-order Landau bias of bilateral trigram measurements*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4174af4fc38cb200b4ac02b9e2bacf8f67a0695a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/landau-query-modes.md?plain=1#L2-L19>.

*Commentary.*

Reversing the ordinate multiplies the shutter by the parity sign of its Walsh mask at every finite smoothing order.

**Theorem 1.2 (The ordered correction for distinct prime clocks).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.joint_ordered_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.joint_ordered_correction` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, first-order Landau bias of bilateral trigram measurements*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4174af4fc38cb200b4ac02b9e2bacf8f67a0695a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/landau-query-modes.md?plain=1#L2-L19>.

*Commentary.*

Take the height limit with multiplicity at each fixed smoothing order. Taking the smoothing limit next kills mixed modes and evaluates each marginal through its Poisson mean.

**Theorem 1.3 (Six ordinary visible biases at bases two and three).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.twoClock_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.twoClock_classification` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, first-order Landau bias of bilateral trigram measurements*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4174af4fc38cb200b4ac02b9e2bacf8f67a0695a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/landau-query-modes.md?plain=1#L2-L19>.

*Commentary.*

Only the three nonconstant even Walsh masks on each margin have a nonzero ordered correction. All six are negative and occur as coordinates of the ordinary one-call Choi matrix.

**Theorem 1.4 (The exact coefficient at base three and mask three).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.base_three_mask_three`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.base_three_mask_three` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, first-order Landau bias of bilateral trigram measurements*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/4174af4fc38cb200b4ac02b9e2bacf8f67a0695a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/landau-query-modes.md?plain=1#L2-L19>.

*Commentary.*

The height-normalized ordered coefficient at base three and mask three equals the negative logarithm of three divided by three times pi.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.base_three_mask_three`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.joint_ordered_correction`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.octantShutter_reflect`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.twoClock_classification`
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff](../../../Weil/ZetaExplicit/LandauFixed/Cutoff.md)
