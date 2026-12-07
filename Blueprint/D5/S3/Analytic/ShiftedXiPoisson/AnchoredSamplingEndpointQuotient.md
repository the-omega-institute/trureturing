# A unique minimizing ratio for the endpoint quotient

## Abstract

The sharp endpoint quadratic cost gap

**Theorem 1.1 (Strict convexity and attainment).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient.endpoint_gap_quotient_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient.endpoint_gap_quotient_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the original three readings with common absolute tolerance and multiplicity cap three at t = y = 1, write C(1,r,1) = 6F(r) + 1/2 and let a be the original cost-minimizing inner ratio. Divide F(r) − F(a) by (r − a)² and extend the quotient at a by F″(a)/2. Its strict convexity on (0,1) implies uniqueness of its attained minimum, at a ratio b < a.

The integral Taylor remainder represents the quotient as an average of F″ along the segment from a to r with weight 1 − s. Strict positivity of F⁽⁴⁾ follows by writing the mixed derivative polynomial as a sum of squares after multiplying by positive reciprocal factors. This makes the averaged curvature strictly convex.

The derivative signs at v = 1491/2116 put v below a and bound the curvature by more than 138 for r ≥ a. The strict comparison at coefficient 69 gives a nonempty sublevel, contained in a compact subinterval by the reciprocal terms at both ends. The resulting minimum characterizes the coefficient at t = y = 1. The exact value and comparison with smaller scales remain open.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient.endpoint_gap_quotient_unique`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness](AnchoredSamplingUniqueness.md)
