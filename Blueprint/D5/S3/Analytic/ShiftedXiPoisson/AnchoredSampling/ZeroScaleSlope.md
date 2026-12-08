# The right-hand slope of the sharp normalized coefficient

## Abstract

First-order approach to the zero-scale quadratic gap

**Theorem 1.1 (The sharp normalized gap coefficient has right-hand slope −39/8 − (17/4)√3).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope.gap_coefficient_right_slope`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope.gap_coefficient_right_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix three anchored readings with a shared absolute tolerance and multiplicity cap three. At each scale 0 < t ≤ 1, take any minimizing ratio a(t) of the normalized cost and any minimizing ratio b(t) of the extended quadratic quotient Q(t,r) about a(t). Both minimizations are over (0,1). Let k(t) = Q(t,b(t)) and k₀ = 81/2 + 27√3. Then (k(t) − k₀)/t tends to −39/8 − (17/4)√3 as t tends to zero through those positive scales.

Write K(r) = 9(3r+1)/(2r²(1−r)). Rationalization of the cost difference and the known limit (a(t)−2/3)/t → 5/324 give a common limit of (Q(t,r)−K(r))/t whenever r tends to b₀ = 1/√3. The optimizing ratios separate in this limit. The inequality K(r) ≥ K(b₀) = k₀ bounds the attained rate below using r = b(t). Optimality at positive scales bounds it above by the same perturbation evaluated at r = b₀.

Zero is an analytic endpoint of the normalized profile. Inverse sampling uses positive scales.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope.gap_coefficient_right_slope`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope](../AnchoredSamplingSlope.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap](../AnchoredSamplingZeroGap.md)
