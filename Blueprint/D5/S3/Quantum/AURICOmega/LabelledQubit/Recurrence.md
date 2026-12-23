# Fixed-band recurrence from logarithmic drift

## Abstract

A quantitative negative log drift forces arbitrarily late returns, and the critical acting-row law meets this criterion away from the center.

**Theorem 1.1 (Stopped logarithm and finite accumulated drift).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_stoppedLog_converges_and_summable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_stoppedLog_converges_and_summable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume a finite measure μ on a measurable space and a real process Y on natural time that is strongly adapted to a filtration. Let L be real and d > 0. At every time and sample Y is at least 1, and log Y at each time is μ-integrable. For every time n and every set measurable in the time-n history and contained in Y(n) > L, assume the integral over that set of log Y(n + 1) + d/Y(n)² is at most the integral of log Y(n).

Let τ be the first time from time zero at which Y ≤ L. Almost surely the logarithm of the stopped process converges to a finite real limit. Almost surely the sequence of costs d/Y(n)² on n < τ, extended by zero at and after τ, is summable.

**Theorem 1.2 (Logarithmic drift forces a hit).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_hits_fixedBand_of_log_drift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_hits_fixedBand_of_log_drift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume a finite measure μ on a measurable space and a real process Y on natural time that is strongly adapted to a filtration. Let L be real and d > 0. At every time and sample Y is at least 1, and log Y at each time is μ-integrable. For every time n and every set measurable in the time-n history and contained in Y(n) > L, assume the integral over that set of log Y(n + 1) + d/Y(n)² is at most the integral of log Y(n).

Almost every sample has some natural time n with Y(n) ≤ L. If a path never hit the band, convergence would bound Y above and the positive reciprocal-square costs could not have finite sum.

**Theorem 1.3 (Logarithmic drift forces arbitrarily late returns).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_returns_fixedBand_of_log_drift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_returns_fixedBand_of_log_drift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume a finite measure μ on a measurable space and a real process Y on natural time that is strongly adapted to a filtration. Let L be real and d > 0. At every time and sample Y is at least 1, and log Y at each time is μ-integrable. For every time n and every set measurable in the time-n history and contained in Y(n) > L, assume the integral over that set of log Y(n + 1) + d/Y(n)² is at most the integral of log Y(n).

For almost every sample, for every natural delay m there is some n ≥ m with Y(n) ≤ L. Applying the hitting result after each deterministic delay gives a common full-measure event.

**Definition 1.4 (Free log increment of a squared coordinate).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.squaredLogIncrement`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.squaredLogIncrement` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For axis i and acting row j, the free logarithmic increment of its squared amplitude is 2 log 2 if j = i and −log 2 otherwise.

**Definition 1.5 (Corrected coordinate height).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.correctedCoordinate`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.correctedCoordinate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For previous row p, population q and axis i, the corrected coordinate is 8 − log(q(i)) minus one third of the free squared-log increment for (i,p). The recurrence argument evaluates it on the positive support.

**Definition 1.6 (Minimum over a nonempty axis set).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.correctedHeight`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.correctedHeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a nonempty finite set I of axes, a previous row and a population, take the minimum of the corrected coordinates over I.

**Theorem 1.7 (Uniform conditional drift of the corrected height).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.critical_correctedHeight_log_drift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.critical_correctedHeight_log_drift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There exist real constants L ≥ 8 and d > 0 that work for every nonempty finite axis set I, previous row p and physical population q whose positive support is exactly I. If the corrected height Y for (I,p,q) exceeds L, take the row-weighted mean over j of the logarithm of the corrected height of the updated pair (j, beat j q), with I fixed. This mean plus d/Y² is at most log Y.

Choose a minimizing coordinate at the current state. Its centered increment has the critical row noise, while the positive logarithmic normalization correction decays exponentially in the height. Above a uniform threshold the one-step logarithmic bound applies.

**Theorem 1.8 (Critical orbits return above a fixed coordinate threshold).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.rowLaw_ae_returns_fixedBand`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.rowLaw_ae_returns_fixedBand` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is a real δ > 0 common to all prescribed previous rows and all physical initial populations that have at least one strictly positive coordinate. For each such initial state, for almost every acting-row path and every natural delay m, there are a time n ≥ m and an axis i whose population at time n is at least δ.

The positive support stays fixed and nonempty. A return of the corrected height to its fixed band bounds the negative logarithm of some occupied population coordinate, giving a uniform positive threshold.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_hits_fixedBand_of_log_drift`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_returns_fixedBand_of_log_drift`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.ae_stoppedLog_converges_and_summable`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.correctedCoordinate`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.correctedHeight`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.critical_correctedHeight_log_drift`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.rowLaw_ae_returns_fixedBand`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence.squaredLogIncrement`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift](CriticalDrift.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw](RowLaw.md)
