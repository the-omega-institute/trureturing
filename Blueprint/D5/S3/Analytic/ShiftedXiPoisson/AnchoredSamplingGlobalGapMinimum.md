# Comparison over every admissible scale

## Abstract

Unit scale uniquely minimizes the attained normalized quadratic gap

**Theorem 1.1 (The attained quadratic-gap coefficient is smallest at unit scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum.gap_strictly_minimized_at_unit_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum.gap_strictly_minimized_at_unit_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the anchored three-reading design with common absolute error tolerance and multiplicity cap three, choose at each admissible scale an interior minimizing ratio of the normalized cost and an interior minimizer of the extended quadratic-gap quotient about that ratio. Every positive scale below one has a strictly larger attained quotient than unit scale.

At scale three quarters, clearing positive denominators in the cost curvature reduces the inequality giving a curvature lower bound of 138 to a polynomial. Its Bernstein coefficients are positive on two rational subintervals. Rationalization of the difference between the costs at two scales and convexity of the negative logarithm composed with positive concave factors transfer the curvature bound in convexity form to every smaller scale.

The supporting-line inequality at the cost optimum then gives 69 as a lower bound for the attained quotient at the smaller scales. The unit-scale value is strictly below 69. For larger scales, strict decrease on the closed interval from three quarters to one gives the required comparison. The smallest coefficient over all admissible scales is therefore the endpoint value.

**Theorem 1.2 (The unit-scale quotient is the greatest uniform coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum.sharp_uniform_three_design_quadratic_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum.sharp_uniform_three_design_quadratic_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same admissible scales and common-error designs, write C for the scaled inverse norm, a for the minimizing inner ratio, and k for the attained quotient at unit scale. The greatest uniform coefficient in the inequality C(t,a(t),1) + k(8-2t)(x/y-a(t))² ≤ y³ C(t,x,y) is k.

At fixed inner-to-outer ratio, compare the original cost to the cost at full outer depth, then apply the normalized quotient inequality. At unit scale, the quotient minimizer is strictly to the left of the cost minimizer. Choosing it as the inner ratio and taking full outer depth attains equality with a positive squared displacement, which rules out every larger coefficient.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum.gap_strictly_minimized_at_unit_scale`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum.sharp_uniform_three_design_quadratic_gap`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient](AnchoredSamplingEndpointQuotient.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison](AnchoredSamplingIntermediateGapComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitCertificate](AnchoredSamplingNearUnitCertificate.md)
