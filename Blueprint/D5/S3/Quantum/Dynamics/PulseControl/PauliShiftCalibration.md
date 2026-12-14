# A shared angle offset in parameter shift

## Abstract

Sharp recovery of a first-harmonic slope from exact readings with a shared unknown angle offset.

**Theorem 1.1 (The slope at the intended center).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.deriv_harmonic_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.deriv_harmonic_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the first harmonic f(x) = c + a cos x + b sin x, the derivative at the intended center x = 0 is b.

**Theorem 1.2 (The readout at the executed center).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.quarter_turn_observed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.quarter_turn_observed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let g(x) = f(x+δ) for a shared offset δ. The half-difference between g(π/2) and g(−π/2) is y = −a sin δ + b cos δ. This is the derivative of f at δ. The companion cosine coefficient is A = a cos δ + b sin δ, and the coefficient rotation preserves A²+y².

**Theorem 1.3 (The entire curve can fit two opposite slopes).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.indistinguishable_slopes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.indistinguishable_slopes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonnegative offset bound ε let d = min(ε, π/2). The two true curves R cos(x−d) and R cos(x+d), with offsets d and −d respectively, produce exactly the same function g(x) = R cos x. Both have squared radius R² and their true slopes are R sin d and −R sin d.

**Theorem 1.4 (Least uniform error from the complete response).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.uniform_error_is_least`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.uniform_error_is_least` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take R,ε ≥ 0 with a²+b² ≤ R² and |δ| ≤ ε. The least attainable uniform absolute error among arbitrary real-valued functions of the entire response is R sin d, with d = min(ε,π/2). The estimator y cos d attains it.

The two curves in `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.indistinguishable_slopes` force the larger of the two errors to be at least R sin d. For the upper bound write b = A sin δ + y cos δ. If ε ≤ π/2, the squared length of the error coefficient vector is 1+cos²ε−2 cos ε cos δ ≤ sin²ε. If ε ≥ π/2, the estimator is zero and |b| ≤ R.

**Theorem 1.5 (Attainment by two quarter-turn readings).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.calibrated_error_is_greatest`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.calibrated_error_is_greatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With nonnegative R and ε, the estimate y cos d has an attained maximum absolute error R sin d over admissible true curves and offsets.

**Theorem 1.6 (Exact worst error of each scalar multiplier).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.multiplier_error_is_greatest`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.multiplier_error_is_greatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For R,ε ≥ 0 the greatest absolute error of ky is R(1−k) when k ≤ 0 and R√(1+k²−2k cos(min(ε,π))) when k ≥ 0. The coefficient vector attains the support bound on the disk. The offset can be chosen as zero for k ≤ 0 or min(ε,π) for k ≥ 0.

**Theorem 1.7 (Unique optimal scalar multiplier).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.multiplier_error_eq_minimax_error_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.multiplier_error_eq_minimax_error_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For R > 0 and ε ≥ 0, the exact error of ky equals the minimax value if and only if k = cos(min(ε,π/2)). At the offset d, the squared length equals sin²d + (cos d−k)², so equality forces the correction term to vanish.

**Theorem 1.8 (Feasible quarter-turn readings).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.compatible_slopes_nonempty_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.compatible_slopes_nonempty_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative R and ε, some true slope is compatible with a given y if and only if |y| ≤ R.

**Theorem 1.9 (Every compatible slope and both saturation thresholds).**

Lean statement: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.compatible_slopes_eq_Icc`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.compatible_slopes_eq_Icc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For ε ≥ 0 and |y| ≤ R, put h = √(R²−y²) and e = min(ε,π). The upper endpoint U(y) equals R for y ≥ R cos e and y cos e + h sin e otherwise. The complete compatible slope set is [−U(−y), U(y)].

At a fixed absolute offset t, the largest slope is y cos t + h sin t when 0 ≤ t ≤ π. Its maximum over allowed offsets occurs at t = min(e, arccos(y/R)) for R > 0. The two-dimensional rectangle of admissible cosine coefficients and offsets is connected. Continuity gives every intermediate slope.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.calibrated_error_is_greatest`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.compatible_slopes_eq_Icc`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.compatible_slopes_nonempty_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.deriv_harmonic_zero`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.indistinguishable_slopes`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.indistinguishable_slopes`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.multiplier_error_eq_minimax_error_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.multiplier_error_is_greatest`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.quarter_turn_observed`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.uniform_error_is_least`
