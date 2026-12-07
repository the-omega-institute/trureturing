# Cofinal approach and a witnessed tail

## Abstract

A nonvanishing scalar path with no critical point near zero has a witnessed limit if its visits to zero are cofinal.

**Theorem 1.1 (A stationary point obstructs a return from the strip).**

Lean statement: `D5/S3/Geometry/Nijenhuis/CofinalTail.witnessed_tail_of_cofinal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/CofinalTail.witnessed_tail_of_cofinal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be a nonempty convex set of real times and let y be a real function continuous on I and nonzero there. Fix δ > 0 and suppose y has a nonzero derivative at every t in I where |y(t)| < δ. Suppose for every ε > 0 and s in I there is a t in I with t ≥ s and |y(t)| < ε. Then for every ε > 0 there is u in I such that |y(t)| < ε for all t in I with t ≥ u.

Choose a strip narrower than the tolerance and no wider than δ or the absolute value at a fixed interior sample of the path. An exit following a visit forces an interior minimum of y² between the sample and the exit. At that minimum both y and its derivative are nonzero, contradicting the derivative test.

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/CofinalTail.witnessed_tail_of_cofinal`
