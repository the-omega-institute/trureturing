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

Suppose H vanishes at all lags with absolute value at least w. When the number n of probes times w is at most L, all phases give the same determinant for every real probe list of length n. If w is nonpositive, the profile vanishes identically.

For two or more probes the three open bands are disjoint. A nonzero determinant term assigns each of its lags to an integer band center and a residual of absolute value less than w. The lags sum to zero because each probe occurs once on each side of the permuted differences. Therefore the residual sum has absolute value less than L and cannot cancel a nonzero integer multiple of L. The total band index is zero, so the phase factors multiply to one.

**Theorem 1.3 (The two oriented cycles give the phase contrast).**

Lean statement: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_equispaced`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_equispaced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use at least three equally spaced probes with positive spacing d and L equal to d times the number of probes. Suppose w is at most 2d and H vanishes at every lag of absolute value at least w. The determinant for phase phi minus the determinant for phase psi comes from the two oriented cycle terms. Their coefficients contain the sign of the cycle, r, and the corresponding powers of H at minus d and d.

The allowed nonzero off-diagonal entries are nearest-neighbor edges and the two corner edges. A nonzero determinant term that uses exactly one corner must move by a unit displacement with the opposite sign at every other vertex. This determines one of the two full cycles. All other terms are phase independent.

At and beyond d equal to w the contrast vanishes. For positive w and L greater than 2w the first eligible number is the integer part of L/w plus one. For even H the oriented weights agree and the phase dependence reduces to twice the difference of the cosines. If H is positive strictly inside the band, r is positive, and the cosines differ, the contrast is nonzero at that order, including when L/w is an integer. The result concerns the kernel determinants. The point-process interpretation uses a scalar occupation model with the appropriate positive contraction.

**Definition 1.4 (Successive gaps over one period).**

Lean statement: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.circularGap`

*Formalization.* `D5/S3/Analytic/MomentMinors/ThreeBandPhase.circularGap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The last gap adds L to the difference from the final probe back to the first probe. This gives positive gaps summing to L for strictly ordered probes with span less than L.

**Theorem 1.5 (The phase contrast is a product over the circular gaps).**

Lean statement: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_ordered`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_ordered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H be even and vanish at every lag of absolute value at least w. Take n at least three and (n minus 1) times w at most L. Positive w gives disjoint open bands whose boundaries may touch. For nonpositive w the support condition forces H to be zero. For strictly ordered probes of span less than L, the difference of the two determinants is the product of H over the circular gaps times twice the amplitude, the sign of an n-cycle, and the difference of the phase cosines.

In a phase-sensitive permutation product the total band index has magnitude one. The residuals all have the same strict sign. A residual of the opposite sign or zero would leave at most n minus 1 residuals to span L, and their absolute sum is strictly below L. In the forward orientation the span rules out negative band indices, so exactly one transition uses the positive side band. Every other transition advances in the probe order. The only possible return is from the last probe to the first, and the other transitions must each advance one place. The reverse orientation follows by inversion. When a circular gap reaches or exceeds w the phase contrast vanishes.

**Theorem 1.6 (Equal gaps maximize contrast for a log-concave profile).**

Lean statement: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_ordered_norm_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_ordered_norm_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the first distinguishing order, L lies strictly below n times w. For positive amplitude and a profile positive on the positive half of the band, concavity of its logarithm there bounds the absolute contrast by the equally spaced value. Strict concavity and a nonzero cosine difference make equality equivalent to all circular gaps being equal.

When all gaps lie inside the band, apply finite Jensen to the logarithm of each positive gap weight. The mean gap is L/n, and exponentiation bounds the product. If a gap falls outside the band the product is zero, while the equally spaced product is positive. Point-process use also requires an admissible occupation.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.circularGap`
- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_eq_of_order_mul_width_le`
- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_equispaced`
- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_ordered`
- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.det_sub_ordered_norm_le`
- Truth anchor: `D5/S3/Analytic/MomentMinors/ThreeBandPhase.kernel`
