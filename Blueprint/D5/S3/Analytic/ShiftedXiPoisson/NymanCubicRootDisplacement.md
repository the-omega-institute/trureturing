# Cubic displacement from the quadratic Nyman balance

## Abstract

Cubic displacement from the quadratic Nyman balance

**Theorem 1.1 (Identify the cubic term in the actual integral balance).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quadratic_gap_integral_error`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quadratic_gap_integral_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two ordered positive gaps, the centered remainder is R₂(a,u²) at a = 1−x. The normalized centered integral is 4/π times the integral of Q(u) R₂(a,u²) over u > 0, where Q(u) = u⁴/((u²+p²)(u²+q²)). Keeping the integral through its quadratic term at depth a = 1−x yields a difference from the full integral equal to the normalizer times the cubic contribution minus a nonnegative error. The stated quartic bound applies at x ≤ 1/2.

**Theorem 1.2 (Read the normalized cubic imbalance at an actual zero).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_balance_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_balance_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Along ordered gap paths with q tending to zero, take actual derivative zeros z in (0,1−q²) at a fixed order. The existence of an eligible zero forces the order to be odd, and the exact pole equals the integral there. Dividing the resulting imbalance by N K leaves the third remainder at unit depth. Partial fractions give K = 2(q⁵−p⁵)/(q²−p²) ≥ 2q³. The quartic error divided by K is bounded by a constant times q.

**Theorem 1.3 (Existence and uniqueness for the quadratic truncation).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_quadratic_gap_root`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_quadratic_gap_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the rescaled interval [c/2, 3c/2], the two-term balance has a uniform positive secant lower bound. The correction at the moving depth is uniformly Lipschitz and is multiplied by N tending to zero. The corrected balance is eventually continuous and strictly increasing, and its limiting values at the two ends have opposite signs. The root lies in the open interval and is unique on the closed interval.

**Theorem 1.4 (The signed displacement at the cubic gap scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_root_displacement`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_root_displacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual and truncated roots both tend to c in rescaled coordinates. The secant of the two-term balance tends to 2(k+2)c^(k+1), and the secant contribution of the quadratic correction tends to zero. At the rescaled actual zero, multiplying the pole imbalance by the rescaled root raised to k+2 gives the limit c^(k+2) C₃(1) after division by N K. Dividing by the positive limiting slope gives c C₃(1)/(2(k+2)) for the displacement on the scale λ N K. The theorem covers arbitrary eventually ordered paths with q tending to zero, for a fixed order and derivative zeros in (0,1−q²).

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_balance_limit`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_root_displacement`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_quadratic_gap_root`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quadratic_gap_integral_error`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect](NymanCubicGapDefect.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison](NymanDepthRemainderComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement](NymanTruncatedBalanceDisplacement.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection](NymanVaryingEndpointThresholdCorrection.md)
