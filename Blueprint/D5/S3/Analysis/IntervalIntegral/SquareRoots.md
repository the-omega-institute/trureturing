# Square roots as sequences of interval maps

## Abstract

The square root on an interval of nonnegative rational numbers as a sequence of interval maps: its characterization by the square and the sign, its integral, the rational numbers with a rational square root, and the intervals on which one map suffices.

A stream extension F on a rational interval D is a sequence of monotone interval maps F(n), each with values inside those of the preceding one, and a computed rate at which the values become narrow for narrow intervals and large n. The value F(p) at a rational point p of D is the sequence of the intervals F(n)([p, p]). It may have no rational member. inside(I, J) says that the interval I lies in J, and mem(x, I) that the number x lies in I.

dyadic(x) says that the intervals x(k) are ordered, nested and at most 2^-k wide, overlap(x, y) that x(k) and y(k) meet at every level k, and within(x, D) that all intervals x(k) lie in D. Real numbers are compared by overlap. late(x) reads x one level later, so that a sum of two such sequences is again at most 2^-k wide.

enc(F, a, b) is the sequence of enclosures of the integral from a to b: level n cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F(n) there. integral(F, a, b) reads these enclosures at computed levels.

between(F, x, y) is the integral from x to y for two sequences of intervals, in whichever order the two numbers lie. An endpoint outside D is first moved to the nearest point of D. primitive(G, F, E) says that for rational x and y in E with x at most y the difference G(y) - G(x) overlaps (y - x) F([x, y]) at every level.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The square root is determined by its square and its sign).**

$${(\forall x, J, \left(\left(\left(0 \le \operatorname{lower}\left(D\right) \land \operatorname{convergent}\left(x\right)\right) \land \operatorname{within}\left(x, D\right)\right) \land \operatorname{convergent}\left(J\right)\right) \Rightarrow \left(\operatorname{overlap}\left(J, \operatorname{along}\left(sqrt, x\right)\right) \Leftrightarrow \left(\operatorname{overlap}\left(J \cdot J, x\right) \land {(\forall n, 0 \le \operatorname{upper}\left(\operatorname{J}\left(n\right)\right))}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/SquareRoots.square_root_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

along(sqrt, x) is the sequence of the values of order n at x(n). convergent says that the intervals are ordered and nested with widths that tend to zero.

This is Omega.SquareRoot.overlap_sqrt_iff.

**Theorem 1.2 (The integral of the square root).**

$$0 \le \operatorname{lower}\left(D\right) \Rightarrow \left(\left(\operatorname{primitive}\left(G, sqrt, D\right) \land {(\forall a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{integral}\left(sqrt, a, b\right), \operatorname{G}\left(b\right) - \operatorname{G}\left(a\right)\right))}\right) \land \left(\operatorname{ordered}\left(D\right) \Rightarrow {(\forall x, y, \left(\operatorname{dyadic}\left(x\right) \land \operatorname{dyadic}\left(y\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{between}\left(sqrt, x, y\right), \operatorname{increment}\left(G, x, y\right)\right))}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/SquareRoots.square_root_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

G is the stream extension of (2/3) x sqrt(x) on D. increment(G, x, y) is the value of G at y minus the value at x, where an endpoint outside D is first moved to the nearest point of D.

These are Omega.SquareRoot.primitive_sqrt, integral_sqrt and integralBetween_sqrt.

**Theorem 1.3 (Which quotients have a rational square root).**

$${(\forall m, n, 0 < n \Rightarrow \left({(\exists s, s \cdot s = \frac{m}{n})} \Leftrightarrow {(\exists q, q \cdot q = m \cdot n)}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/SquareRoots.quotient_is_rational_square_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

m, n and q are natural numbers, and s is a rational number.

This is Omega.Arithmetic.natDiv_square_iff.

**Theorem 1.4 (Between two rational numbers one has no rational square root).**

$${(\forall a, b, a < b \Rightarrow {(\exists x, \left(\left(a < x \land x < b\right) \land {(\forall r, \neg r \cdot r = x)}\right) \land {(\forall I, H, \operatorname{mem}\left(x, I\right) \Rightarrow \left(\neg \operatorname{meets}\left(\operatorname{H}\left(x\right) \cdot \operatorname{H}\left(x\right), x\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/SquareRoots.exists_rational_without_square_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

x and r are rational numbers, H is an interval extension on the interval I of a function with rational values at rational points, and meets says that two intervals have a common point.

The number is that of Omega.Arithmetic.exists_not_rational_square, and the last part is the argument of Omega.Integral.exists_point_without_root for every interval that contains it.

**Theorem 1.5 (When one map of intervals gives the square root).**

$$\left(0 \le \operatorname{lower}\left(D\right) \land \operatorname{ordered}\left(D\right)\right) \Rightarrow \left({(\exists H, {(\forall x, \operatorname{mem}\left(x, D\right) \Rightarrow \operatorname{overlap}\left(\operatorname{sqrt}\left(x\right), \operatorname{H}\left(x\right)\right))})} \Leftrightarrow \left(\operatorname{lower}\left(D\right) = \operatorname{upper}\left(D\right) \land {(\exists r, r \cdot r = \operatorname{lower}\left(D\right))}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/SquareRoots.square_root_has_interval_extension_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

H runs through the interval extensions of functions with rational values at rational points. On an interval of positive length no such extension has the values of the square root.

This is Omega.SquareRoot.sqrt_extension_iff.

## References

- Truth anchor: `D5/S3/Analysis/IntervalIntegral/SquareRoots.exists_rational_without_square_root`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/SquareRoots.quotient_is_rational_square_iff`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/SquareRoots.square_root_has_interval_extension_iff`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/SquareRoots.square_root_iff`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/SquareRoots.square_root_integral`
