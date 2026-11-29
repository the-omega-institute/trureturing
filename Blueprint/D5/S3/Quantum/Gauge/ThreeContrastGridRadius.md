# The sharp uniform radius for three calibrated contrasts

## Abstract

How closely can grid-valued corrections track three contrasts whose sum is zero?

Three cyclic calibration corrections sum to zero. With positive step q, their grid indices must be integers that also sum to zero. The error is the largest absolute coordinate difference between a desired correction and its grid approximation.

**Theorem 1.1 (Exact uniform covering radius).**

Lean statement: `D5/S3/Quantum/Gauge/ThreeContrastGridRadius.covers_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/ThreeContrastGridRadius.covers_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real radius r covers every real zero-sum correction exactly when r is at least two thirds of q. Divide by q. The integer interval about each coordinate of radius two thirds is nonempty. The three lower endpoints sum to an integer strictly below one, and the upper endpoints sum to an integer strictly above minus one. The intervals therefore contain a zero-sum choice. The normalized triple (1/3, 1/3, −2/3) admits no smaller radius: its first two indices would have to vanish, forcing the last to vanish too.

## References

- Truth anchor: `D5/S3/Quantum/Gauge/ThreeContrastGridRadius.covers_iff`
