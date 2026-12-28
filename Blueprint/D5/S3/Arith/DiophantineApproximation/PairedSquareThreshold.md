# Paired squared thresholds and ratio bounds

## Abstract

Paired squared threshold observations give an exact interval of integer thresholds and certify a strict ratio interval with a unimodular denominator bound.

**Theorem 1.1 (Exact integer threshold interval).**

Lean statement: `D5/S3/Arith/DiophantineApproximation/PairedSquareThreshold.realization_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/PairedSquareThreshold.realization_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A row has integer coefficients l, j, k, a positive integer scale, and squared length N = l² + j² + k². Its two tests compare the scaled squares of lx + jy ± kz with Nm. The shared integers z and m satisfy z² ≤ m. Both tests must either strictly exceed the threshold or both be at most the threshold. Each open row requires scale times k² at most N. A zero-length row is always closed, so prescribing it to be open makes the pattern infeasible.

The normalized planar score is scale times (lx + jy)² divided by max(1, N). Zero-length rows have score zero. In an open row the smaller of the two magnitudes exceeds the threshold after scaling and squaring. It is the absolute difference of the magnitudes of lx + jy and kz. The bound on the third term forces the planar magnitude itself to exceed the threshold. Averaging the squares in a closed row gives the weak planar upper bound. Both reduced tests are realized simultaneously by z = 0.

For finitely many rows, the smallest nonnegative integer covering all closed scores is the maximum of zero and their ceilings. A fixed integer m is feasible exactly when it is at least this lower endpoint and strictly below each open score. Some integer threshold is feasible precisely when the lower endpoint itself passes the open tests. Empty families use lower endpoint zero.

**Theorem 1.2 (Strict ratio interval and unimodular denominator bound).**

Lean statement: `D5/S3/Arith/DiophantineApproximation/PairedSquareThreshold.coordinate_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/PairedSquareThreshold.coordinate_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Select three comparisons, each from an open row to a closed row of the observed pattern. The difference of the projected scores after clearing their positive denominators is strictly positive. A comparison using reflected rows with the same scale and third coefficient and with lj > 0 forces xy > 0.

The other two comparisons come with factor identities for their cleared quadratic differences at all integer planar coordinates. Each linear cofactor has nonnegative coefficients with positive sum. At (|x|, |y|) the cofactors are positive, so the other factors give c|x| < d|y| and f|y| < e|x|. With d and f positive this is c/d < |y|/|x| < e/f.

When de − cf = 1, each integral cross difference is at least one. The sum of the lower cross difference multiplied by f and the upper cross difference multiplied by d equals |x|. Every actual realization therefore has |x| ≥ d + f.

## References

- Truth anchor: `D5/S3/Arith/DiophantineApproximation/PairedSquareThreshold.coordinate_bound`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/PairedSquareThreshold.realization_iff`
