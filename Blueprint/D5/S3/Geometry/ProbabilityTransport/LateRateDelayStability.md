# Joint rate-law and delay stability from late commands

## Abstract

One equally spaced late command per distinct positive rate suffices for joint stability in the abstract clipped hyperbolic-sine model.

**Theorem 1.1 (One sufficiently late command per rate).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/LateRateDelayStability.exists_late_uniform_stable_schedule`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/LateRateDelayStability.exists_late_uniform_stable_schedule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite family of distinct positive rates and a fixed offset interval from minus the radius to the radius. The commands are the start time plus the integer indices of the rates. Choose the start time and a positive constant together, before the tables or offsets are chosen. Both tables have total mass one. The first is nonnegative and the comparison table may have signed entries. If the two sets of model means differ at most by eta at every command, the offset difference and every cell difference are at most the constant times eta. At radius zero both offsets are zero. A negative radius admits no offsets, and an empty table cannot have probability mass one.

At sufficiently late commands every clipped argument is nonnegative. The two exponential terms of each response form two matrices with nodes given by the exponentials of the rates and of their negatives. The positive-term matrix is a transposed Vandermonde matrix and is invertible because the rates are distinct. Its inversion and the start-time exponential scaling leave a perturbation with two factors bounded by the exponential of minus the smallest rate times the start time.

From the positive amplitudes, sum the table reconstructed at a comparison offset. Both mass sums cancel, and nonnegativity of the first table makes the residual summands share the sign of the offset difference. The exponential has a uniform positive lower slope in magnitude on the allowed interval. This bounds the offset difference and then the mass differences by the positive-amplitude error. On the same bounded interval the negative-amplitude error is Lipschitz in those two differences. A sufficiently late start absorbs it into the positive-amplitude estimate.

Equal rates make their two weights interchangeable at every command. A zero rate has zero response at every command, so a table supported there leaves its offset unidentifiable. For a single positive rate, dropping the mass constraints lets a rescaled mass compensate a change of offset at one late command. With one positive rate and both masses equal to one, a fixed command has zero response once either offset goes far enough below zero. Holding the other offset at zero keeps the mean discrepancy bounded while the offset difference grows without bound.

The fixed gain is log two divided by the square root of two and each response uses the positive part of the effective time times the rate minus log two. The guarantee concerns deterministic differences between those model means. The three-clock first-prime window has length log three minus log two, which is less than the unit command spacing. The minimum number of commands within that window and finite-trial estimation remain open.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/LateRateDelayStability.exists_late_uniform_stable_schedule`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/FiniteRateDelayStability](FiniteRateDelayStability.md)
