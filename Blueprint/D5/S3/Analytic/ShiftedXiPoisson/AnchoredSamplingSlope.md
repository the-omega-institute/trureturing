# Sharp small-scale displacement of the optimal three-reading ratio

## Abstract

The normalized displacement of the optimal inner ratio increases with the sampling scale.

**Theorem 1.1 (Sharp slope of the optimal inner ratio).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope.original_minimizer_sharp_slope`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope.original_minimizer_sharp_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each 0 < t ≤ 1 take a minimizing pair (xₜ,yₜ) for the original inverse sampling cost. The three readings at depths 0, txₜ and tyₜ have a common absolute error bound, the multiplicity cap is three, and the feasible ratios satisfy 0 < xₜ < yₜ ≤ 1. The outer ratio equals one.

The quotient q(t) = (xₜ−2/3)/t strictly increases throughout (0,1] and has right limit 5/324 at zero. Consequently xₜ > 2/3+(5/324)t for every positive admissible scale. The right limit excludes every larger coefficient from a uniform linear lower bound.

Set u=1−xₜ and s=√(1−txₜ). The threshold equality implies stationarity in the square-root coordinate. Subtracting the polynomial value at s from its value at one gives 12(xₜ−2/3)=(1−s)(4−10u−u²s). Rationalization expresses q(t) as xₜ(4−10u−u²s)/[12(1+s)]. The optimal ratio increases with t, so u and s decrease, the positive numerator increases and the positive denominator decreases. A uniform bound on q first gives xₜ→2/3, and continuity of the explicit quotient gives the limit.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope.original_minimizer_sharp_slope`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingRatioThreshold](AnchoredSamplingRatioThreshold.md)
