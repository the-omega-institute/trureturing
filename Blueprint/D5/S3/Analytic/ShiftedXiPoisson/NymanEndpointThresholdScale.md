# The threshold scale as two upper depths approach one

## Abstract

Nyman derivative thresholds for a moving upper pair

**Theorem 1.1 (A unique derivative threshold for the upper pair).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale.eventually_unique_endpoint_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale.eventually_unique_endpoint_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Set b = 1 − ε² and let g be the interpolation residual quotient for the upper set {1,b}. For every fixed even order k, including zero, all sufficiently small positive ε give a unique zero of g⁽ᵏ⁾ in (0,b). The normalized derivative has a positive sign at x = ε and a negative sign at x = 1/2. Continuity gives the zero. The fixed-block odd derivative bound gives strict decrease of g⁽ᵏ⁾ throughout (0,b).

**Theorem 1.2 (The exact scale of the derivative threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale.endpoint_threshold_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale.endpoint_threshold_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix an even k, including zero. For any real-valued function z of ε such that z(ε) lies in (0,1−ε²) and g⁽ᵏ⁾(z(ε)) = 0 for all sufficiently small positive ε, z(ε) raised to k+2 and divided by ε tends to 2(k+1).

Write b = 1−ε² with 0 < ε < 1. After division by the node polynomial, the subtracted interpolant's slope term is −(2−ε)/(ε(1−ε)²(b−x)). Separate that term and the rational terms at zero to obtain, for 0 < x < b, ε x^(k+2) g⁽ᵏ⁾(x)/k! = ε Rₖ(ε,x) − x^(k+2) Sₖ(ε,x). The coefficients are continuous at (0,0), where Rₖ = 4(k+1) and Sₖ = 2.

At every fixed x in (0,1) the derivative eventually has negative sign, so strict decrease puts the root below x and forces z(ε) to tend to zero. At the root the normalized power equals Rₖ/Sₖ, giving the stated limit.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale.endpoint_threshold_scale`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale.eventually_unique_endpoint_threshold`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic](NymanOddGridAsymptotic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock](NymanPrescribedUpperBlock.md)
