# The second correction to the three-node Nyman integral

## Abstract

The next coefficient at zero depth

**Theorem 1.1 (An exact coefficient for independently shrinking gaps).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection.zero_depth_resolvent_second_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection.zero_depth_resolvent_second_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix an order k, put n = k+3, and evaluate the three-node integral I at depth zero. The half-line integral I includes the factor 4/π. Let q tend to zero with 0 < p < q eventually, and set N = pq(p+q). The expression (NI − 2 + 2npq)/N tends to twice the sum of (n−j) times the central binomial coefficient at j divided by 4^j, for j from zero through n−1.

Write A(u) = 1/[(u²+p²)(u²+q²)]. Its half-line mass is π/(2N). The substitution u = pq/v gives the mass of u²A(u) as π/[2(p+q)]. These masses give the constant term 2 and the quadratic contribution −2npq.

The smooth factor is the n-th power of r(u) = 1/(1+u²). After removing the constant and quadratic terms, the remaining factor is u⁴ times the sum of (n+1−j)r(u)^j for j from one through n. The gap product in the denominator leaves a factor between zero and one which tends to one at every positive u. The sum is bounded by n(n+1)r(u)/2. This common bound permits the ratio p/q to vary. The inverse-quadratic moments follow from the arctangent integral and integration of the derivative of u times a power of r(u).

The statement fixes the evaluation depth at zero. The variation of the evaluation depth at a derivative zero requires a separate estimate.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection.zero_depth_resolvent_second_correction`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale](NymanThreeEndpointThresholdScale.md)
