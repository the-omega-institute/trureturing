# The first correction for two shrinking endpoint gaps

## Abstract

First correction to the three-node Nyman resolvent

**Theorem 1.1 (The normalized resolvent has a first correction of order pq).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection.scaled_integral_first_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection.scaled_integral_first_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix a natural order k. Suppose q tends to zero as ε tends to zero from above, and 0 < p < q eventually. Let the evaluation depth x tend to ξ < 1/2. Write N = pq(p+q) and I for the integral term of the three-node residual, including its factor 4/π. Then [2(1−x)^−(k+1)−NI]/(pq) tends to 2[2(1−ξ)^−(k+1)+(k+1)(1−ξ)^−(k+2)].

Subtract the smooth factor's value at spectral coordinate u from its value at zero. The difference is the square of the spectral coordinate times a continuous function. The value of that continuous factor at zero follows from a finite geometric sum. Rescale the resulting weighted kernel by q. At r=p/q, its density is (1+r)w²/[(r²+w²)(1+w²)]. It has mass π/2 and is bounded by 2/(1+w²). Dominated convergence for the difference from the limiting smooth factor uses this common bound for every ratio in (0, 1).

**Theorem 1.2 (The normalized pole balance at the derivative zero).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection.pole_balance_first_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection.pole_balance_first_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Take any eventual family of zeros z inside (0, 1−q²) for the k-th derivative of the residual. A zero implies that k is odd because the even-order derivative is strictly negative on this interval. The leading scale forces z to zero. In the first correction, evaluate at x=z and substitute the pole term for the integral by the equality at the zero. In the Lean formula scaledPole includes the factor z^(k+2). The limit is 2(k+3). This compares the two terms in the balance while keeping the actual evaluation depth and both endpoint depths.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection.pole_balance_first_correction`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection.scaled_integral_first_correction`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale](NymanThreeEndpointThresholdScale.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale](NymanVaryingEndpointThresholdScale.md)
