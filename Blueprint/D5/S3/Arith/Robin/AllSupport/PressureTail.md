# Robin pressure at a real pricing height

## Abstract

A two-sided comparison of the actual Robin pressure and the Chebyshev tail.

**Theorem 1.1 (Same-height pressure bounds).**

Lean statement: `D5/S3/Arith/Robin/AllSupport/PressureTail.centered_pressure_tail_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/AllSupport/PressureTail.centered_pressure_tail_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At real heights x at least 10000, the negative Chebyshev tail minus the centered Robin pressure is bounded below by the all-support prime cost and above by six over the square root of x plus four over x. The lower estimate applies the valuation-cost ledger to an actual optimizer at x. The upper estimate evaluates the prefix lcm at the same price and uses its terminal Euler factors, omitted Mertens terms and prime-power contribution.

## References

- Truth anchor: `D5/S3/Arith/Robin/AllSupport/PressureTail.centered_pressure_tail_bounds`
- Dependency: [D5/S3/Arith/Robin/ActualTwoPriceDefect](../ActualTwoPriceDefect.md)
- Dependency: [D5/S3/Arith/Robin/AllSupport/Cost](Cost.md)
