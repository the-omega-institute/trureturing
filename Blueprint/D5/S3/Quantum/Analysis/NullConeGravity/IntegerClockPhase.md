# The integer clock phase criterion

## Abstract

The integer quadratic and cubic phases of a clock hold determine whether it gives a pure cubic sign.

**Theorem 1.1 (Three pair phases vanish and the cubic phase is minus one).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/IntegerClockPhase.integer_clock_phase_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/IntegerClockPhase.integer_clock_phase_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take three signed integer pair coefficients, a signed integer cubic coefficient, and a real clock interval. Let g be the positive greatest common divisor of the pair coefficients and h the greatest common divisor of g and the cubic coefficient.

All three pair exponentials equal one and the cubic exponential equals minus one exactly when g divided by h is even and the clock interval is an odd integer multiple of pi divided by h.

Bézout's identity combines the three unit phase conditions into the lattice for the pair divisor g. After division by h, the reduced pair divisor and reduced cubic coefficient are coprime. The half-turn imposes an odd integer in the reduced cubic condition, which gives the stated parity and the complete set of intervals.

In the unequal-gap tensor-mode example, the pair coefficients are minus 152, minus 156 and minus 288, and the cubic coefficient is 134. The two greatest common divisors are 4 and 2, so the first positive interval is pi divided by two.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/IntegerClockPhase.integer_clock_phase_iff`
