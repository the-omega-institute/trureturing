# Sharp quadratic displacement of the optimal three-reading ratio

## Abstract

The optimal inner ratio has a sharp quadratic lower bound throughout the allowed scale range.

**Theorem 1.1 (Sharp quadratic displacement for the original inverse norm).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingQuadratic.original_minimizer_sharp_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingQuadratic.original_minimizer_sharp_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each 0 < t ≤ 1 take a minimizing pair (xₜ,yₜ) for the original inverse sampling cost. The three readings at depths 0, txₜ and tyₜ have a common absolute error tolerance, the multiplicity cap is three, and the feasible ratios satisfy 0 < xₜ < yₜ ≤ 1.

The quotient Q(t) = [xₜ−2/3−(5/324)t]/t² strictly increases on (0,1] and tends from the right to 199/23328 at zero. For every admissible scale, the strict lower bound is xₜ > 2/3 + (5/324)t + (199/23328)t². With the constant and linear terms fixed, the right limit makes 199/23328 the greatest uniform quadratic coefficient.

Write d=xₜ−2/3, q=d/t and s=√(1−txₜ). Split the slope formula at s=1 and use (1−s)/t=xₜ/(1+s). Then Q(t) equals [23/72+d(10−d)/24]q + xₜ²(xₜ²+8xₜ−5)/[24(1+s)²]. Order of xₜ and q and the decrease of s give the strict comparison. The two terms have limits 115/23328 and 7/1944.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingQuadratic.original_minimizer_sharp_quadratic`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingScaleOrder](AnchoredSamplingScaleOrder.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope](AnchoredSamplingSlope.md)
