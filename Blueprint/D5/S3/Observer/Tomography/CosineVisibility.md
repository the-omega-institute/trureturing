# Recovery of signed visibility from consecutive cosine gains

## Abstract

Recovery of signed visibility from consecutive cosine gains

This source is the proposition on finite cosine readouts in Omega Unification, Component Readouts and Zero Clocks. The written derivation is in issue 6142 of trureturing-books, comment 7433931778. Request 1573 records the scope.

**Theorem 1.1 (The noiseless middle eigenvalue recovers the signed visibility).**

Lean statement: `D5/S3/Observer/Tomography/CosineVisibility.recover_visibility_as_negative_median`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/CosineVisibility.recover_visibility_as_negative_median` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m phases with normalized weights, the gain-k reading is the visibility times the weighted cosine moment at k. Build a matrix on the indices 0 through 4m with diagonal zero and gain |i−j| at each off-diagonal entry. Its middle eigenvalue is minus the visibility.

The cosine subtraction identity expresses the normalized moment matrix with m cosine vectors and m sine vectors. Its rank is at most 2m. The zero-noise median theorem then gives the signed value.

**Theorem 1.2 (The clipped median attains the upper bound).**

Lean statement: `D5/S3/Observer/Tomography/CosineVisibility.visibilityEstimate_error`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/CosineVisibility.visibilityEstimate_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a visibility between minus one and one, let each of the 4m data values differ from its true reading by at most ε. When 4mε is below one, clip the negative noisy middle eigenvalue to the visibility interval. Otherwise use zero. The resulting absolute error is at most min(4mε,1).

Each row has 4m possible off-diagonal errors. The resulting eigenvalue bound survives clipping because the true visibility lies in the interval.

**Theorem 1.3 (Every deterministic estimate incurs the same worst-case lower bound).**

Lean statement: `D5/S3/Observer/Tomography/CosineVisibility.visibility_minimax_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/CosineVisibility.visibility_minimax_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each m greater than zero and ε nonnegative, any deterministic function of the 4m observed gains has error at least h=min(4mε,1) on some uniformly weighted m-phase probability law, visibility in the physical interval, and observations within ε of all its readings.

Split the nontrivial (4m+1)-st roots into two sets of m conjugate pairs. With uniform weights and visibilities +h and −h, the two reading vectors differ by −h/(2m) in every coordinate. Their midpoint is admissible for either law. The triangle inequality gives the lower bound.

**Theorem 1.4 (The first 4m−1 gains can give the same exact data at opposite visibilities).**

Lean statement: `D5/S3/Observer/Tomography/CosineVisibility.visibility_first_gains_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/CosineVisibility.visibility_first_gains_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive m there are two m-phase laws with uniform weights whose readings agree at each positive gain below 4m, with respective visibilities +1 and −1.

A half-step rotation of the 4m-th roots forms m plus m conjugate pairs. The nonconstant power sums vanish throughout the stated gain range.

## References

- Truth anchor: `D5/S3/Observer/Tomography/CosineVisibility.recover_visibility_as_negative_median`
- Truth anchor: `D5/S3/Observer/Tomography/CosineVisibility.visibilityEstimate_error`
- Truth anchor: `D5/S3/Observer/Tomography/CosineVisibility.visibility_first_gains_collision`
- Truth anchor: `D5/S3/Observer/Tomography/CosineVisibility.visibility_minimax_lower`
- Dependency: [D5/S3/Observer/Tomography/HermitianMedianPerturbation](HermitianMedianPerturbation.md)
