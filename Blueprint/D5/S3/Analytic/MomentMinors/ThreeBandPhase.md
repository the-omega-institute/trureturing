# Phase contrast in three-band spectral determinants

## Abstract

Lag support controls which determinant orders detect the phase of a three-band kernel.

**Definition 1.1 (A kernel with three lag bands).**

Lean statement: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.kernel`

*Formalization.* `D5/S3/Analytic/MomentMinors/ThreeBandPhase.kernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The central band is given by a real profile H. Add translates by L and minus L with coefficients r times exp of the positive and negative phase, respectively.

**Theorem 1.2 (Phase cancellation below the band separation).**

Lean statement: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_eq_of_order_mul_width_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_eq_of_order_mul_width_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose H vanishes at and beyond a positive half-width w. When the number n of probes times w is at most L, all phases give the same determinant for every real probe list of length n.

For two or more probes the three open bands are disjoint. A nonzero determinant term assigns each of its lags to an integer band center and a residual of absolute value less than w. The lags sum to zero because the columns are permuted. Therefore the residual sum has absolute value less than L and cannot cancel a nonzero integer multiple of L. The total band index is zero, so the phase factors multiply to one.

**Theorem 1.3 (The two oriented cycles give the phase contrast).**

Lean statement: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_equispaced`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_equispaced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use an even profile, disjoint open bands, and equally spaced probes at spacing d equal to L divided by the number of probes. When d is at least w/2 and below w, the two phases give a determinant difference equal to twice r, times the sign of the full cycle, times H(d) to the number of probes, times the difference of the phase cosines.

The allowed nonzero off-diagonal entries are nearest-neighbor edges and the two corner edges. A term using one corner but not the opposite corner must move by a unit displacement with the opposite sign at every other vertex. This determines one of the two full cycles. All other terms are phase independent.

For L greater than 2w the first eligible number is the integer part of L/w plus one. If H is positive strictly inside the band, r is positive, and the phase cosines differ, the determinant difference is nonzero at that order. Endpoint vanishing matters when L/w is an integer. The result concerns the kernel determinants. The point-process interpretation uses a scalar occupation model with the appropriate positive contraction.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_eq_of_order_mul_width_le`
- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_equispaced`
- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.kernel`
