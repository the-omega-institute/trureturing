# The threshold scale as three upper depths approach one

## Abstract

Nyman derivative thresholds for three moving upper depths

**Theorem 1.1 (A unique threshold below the three upper depths).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale.eventually_unique_three_node_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale.eventually_unique_three_node_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix 0 < a < b and an odd derivative order k. For the upper set {1, 1 − ε²a², 1 − ε²b²}, the k-th derivative of the residual quotient has a unique zero in (0, 1 − ε²b²) for sufficiently small positive ε. The derivative is positive at ε² and negative at every fixed depth in (0, 1/2) once ε is small enough. The intervening even derivative has negative sign because the upper set has odd cardinality. Continuity and strict decrease identify the root.

**Theorem 1.2 (The exact coefficient depends on the two positive distances).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale.three_node_threshold_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale.three_node_threshold_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix 0 < a < b and an odd natural order k. Suppose z(ε) lies in (0, 1 − ε²b²) and the k-th residual derivative vanishes there for all sufficiently small positive ε. Then z(ε)^(k+2)/ε³ tends to 2(k+1)ab(a+b) as ε decreases to zero.

Divide the derivative by k! to obtain the pole term minus the integral term, including its multiplier 4/π. At a depth x in (0, 1 − ε²b²), the resolvent uses s = 1 + u² with u > 0. The factor s − 1 in the node polynomial cancels the numerator's u². Substituting u = εv leaves two factors (v² + a²) and (v² + b²) and produces the factor ε⁻³. Their reciprocal product has integral π/[2ab(a+b)] over v > 0. A multiple of (v² + a²)⁻¹ dominates the rescaled integrand near the limiting root.

Strict decrease and the negative sign at each fixed small depth force z(ε) to zero. Multiplying the pole term by z^(k+2) gives the limit 4(k+1). Multiplying the integral term by ε³ gives 2/[ab(a+b)]. At the common zero the ratio of these limits gives the asserted coefficient. With a = 1, b = 2, and k = 1 the coefficient is 24.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale.eventually_unique_three_node_threshold`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale.three_node_threshold_scale`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign](NymanEarlyThresholdSign.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock](NymanPrescribedUpperBlock.md)
