# Sharp amplification near singular translated Nyman grids

## Abstract

The Nyman sampling inverse has a nonzero rank-one limit after rescaling near a singular grid.

**Theorem 1.1 (The deepest node gives a positive square-root coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_endpoint_sqrt_slope`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_endpoint_sqrt_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

Fix M ≥ 2 strictly increasing offsets starting at zero, with last offset less than one. Let b be one minus the last offset. Let D(t) be the coefficient of degree M minus one in the interpolant of H(r) = (1 + √(1 − r))²/r² on depths t plus those offsets. As t approaches b from below, (D(t) − D(b))/√(b − t) tends to two divided by the product of all gaps between the last offset and each earlier offset. This constant is positive.

The barycentric denominators do not change with translation. Writing s = √(b − t), the last numerator is (1 − s) to the power −2 and has derivative two at zero. Every other node stays in the interior and has zero derivative with respect to s at zero.

**Theorem 1.2 (Rescaling by the interpolation coefficient gives a rank-one operator limit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_scaled_inverse_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_scaled_inverse_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

Take M ≥ 2 ordered offsets as above and a singular admissible translate c with D(c) = 0 and 0 < c ≤ b. The forward map A(t) sends the M signed weights on multiplicities one through M to their Nyman coefficient readings. Its two-sided inverse exists at every admissible translate with D(t) nonzero. Both spaces carry the maximum norm.

Let K(t) interpolate H, and let N(t,y) interpolate readings y divided at each node r by (1 + k)r² with k = (1 − √(1 − r))/(1 + √(1 − r)). In polynomial coordinates, the scaled inverse has polynomial L(t,y)(1 + X K(t)) − D(t) X N(t,y), where L(t,y) is the coefficient of degree M minus one in N(t,y). The two terms of degree M cancel.

Along regular admissible translates tending to c, D(t) times the inverse converges in operator norm to y mapped to L(c,y) times v. The coordinates of v under the weight-to-polynomial map polynomialCoordinates are the first M coefficients of 1 + X K(c). The constant coefficient is one. Normalized samples of X to the power M minus one show that the functional L(c,·) is nonzero.

**Theorem 1.3 (An interior singularity has inverse-distance amplification).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_interior_inverse_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_interior_inverse_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

For odd M ≥ 3 and a singular interior translate c, the sampling inverse exists on a punctured neighborhood of c. Its operator norm multiplied by the distance from t to c tends to a strictly positive finite limit. The derivative of D at c has magnitude at least 2M. The limiting constant is the norm of the rank-one limit divided by that derivative magnitude.

**Theorem 1.4 (A singular right endpoint has inverse-square-root amplification).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_endpoint_inverse_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_endpoint_inverse_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

For M ≥ 2 and a singular right endpoint b, the sampling inverse exists for translates sufficiently close from the left. Its operator norm multiplied by √(b − t) tends to a strictly positive finite limit. The limiting constant is the norm of the rank-one limit divided by the positive square-root coefficient of D. The norms quantify worst-case errors in signed readings at the fixed finite support and fixed offsets.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_endpoint_inverse_norm`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_endpoint_sqrt_slope`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_interior_inverse_norm`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability.translated_scaled_inverse_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient](TranslatedSamplingCoefficient.md)
