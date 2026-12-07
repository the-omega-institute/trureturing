# Robin score increments at a prime

## Abstract

Inserting one prime into the squarefree primorial gives an exact change in the Robin log score. At large prime cutoffs its normalized signed slope tracks the Chebyshev theta error.

**Definition 1.1 (Primorial before insertion).**

Lean statement: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.primorialBefore`

*Formalization.* `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.primorialBefore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lower primorial is the product of the primes strictly below the prime cutoff.

**Definition 1.2 (Slope of the Robin log score).**

Lean statement: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope`

*Formalization.* `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the log scores of the two consecutive squarefree primorials and divide by the increment in their log sizes.

**Definition 1.3 (Logarithmic clock before insertion).**

Lean statement: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.lowerLog`

*Formalization.* `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.lowerLog` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At p the lower clock is theta(p) − log(p).

**Theorem 1.4 (Exact Euler and integral terms).**

Lean statement: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope_eq_euler_sub_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope_eq_euler_sub_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplicativity supplies the Euler gain log(1+1/p). The change in the Robin denominator is the integral of 1/(t log t) from the lower log size to the upper one. Both are divided by log p.

**Theorem 1.5 (Signed Chebyshev asymptotic).**

Lean statement: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope_signed_asymptotic`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope_signed_asymptotic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the slope by p² log p gives A(p)(theta(p) − p) with additive error of absolute value at most 3 log p at sufficiently large primes. The coefficient A is positive eventually and tends to one. The proof uses the prime number theorem and the sign of the activation-density derivative.

## References

- Truth anchor: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.lowerLog`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.primorialBefore`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope_eq_euler_sub_integral`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope.slope_signed_asymptotic`
- Dependency: [D5/S3/Arith/Robin/ActualRobinClockCovariance](../ActualRobinClockCovariance.md)
- Dependency: [D5/S3/Arith/Robin/EulerLayerRootCorrection](../EulerLayerRootCorrection.md)
- Dependency: [D5/S3/Arith/Robin/GronwallAbundant/Local](../GronwallAbundant/Local.md)
