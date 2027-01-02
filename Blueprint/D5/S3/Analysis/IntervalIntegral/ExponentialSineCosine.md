# The exponential function, the sine and the cosine

## Abstract

The exponential function, the sine and the cosine as sequences of interval maps given by their power series: addition formulas, positivity and integrals, also between numbers given by intervals.

A stream extension F on a rational interval D is a sequence of monotone interval maps F(n), each with values inside those of the preceding one, and a computed rate at which the values become narrow for narrow intervals and large n. The value F(p) at a rational point p of D is the sequence of the intervals F(n)([p, p]). It may have no rational member. inside(I, J) says that the interval I lies in J, and mem(x, I) that the number x lies in I.

dyadic(x) says that the intervals x(k) are ordered, nested and at most 2^-k wide, overlap(x, y) that x(k) and y(k) meet at every level k, and within(x, D) that all intervals x(k) lie in D. Real numbers are compared by overlap. late(x) reads x one level later, so that a sum of two such sequences is again at most 2^-k wide.

enc(F, a, b) is the sequence of enclosures of the integral from a to b: level n cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F(n) there. integral(F, a, b) reads these enclosures at computed levels.

between(F, x, y) is the integral from x to y for two sequences of intervals, in whichever order the two numbers lie. An endpoint outside D is first moved to the nearest point of D. primitive(G, F, E) says that for rational x and y in E with x at most y the difference G(y) - G(x) overlaps (y - x) F([x, y]) at every level.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The interval values belong to the power series).**

$${(\forall s, D, I, x, n, m, \left(\left(\left(\left({(\forall k, \operatorname{abs}\left(\operatorname{s}\left(k\right)\right) \le 1)} \land \operatorname{ordered}\left(I\right)\right) \land \operatorname{inside}\left(I, D\right)\right) \land \operatorname{mem}\left(x, I\right)\right) \land n \le m\right) \Rightarrow \operatorname{mem}\left(\operatorname{partialSum}\left(s, m, x\right), \operatorname{series}\left(s, D, n, I\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.partial_sums_in_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

partialSum(s, m, x) is the sum of s(k) x^k / k! for k up to m, and series(s, D, n, I) the value of order n at I of the stream extension with this power series.

This is Omega.PowerSeries.partialSum_mem_dividedExtension.

**Theorem 1.2 (The exponential function of a sum).**

$${(\forall I, J, K, n, \left(\left(\left(\left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \land \operatorname{ordered}\left(K\right)\right) \land \operatorname{inside}\left(I, D\right)\right) \land \operatorname{inside}\left(J, E\right)\right) \land \operatorname{inside}\left(K, B\right)\right) \land \operatorname{meets}\left(K, I + J\right)\right) \Rightarrow \operatorname{meets}\left(\operatorname{exp}\left(n, K\right), \operatorname{exp}\left(n, I\right) \cdot \operatorname{exp}\left(n, J\right)\right))} \land {(\forall x, y, \left(\operatorname{mem}\left(x, D\right) \land \operatorname{mem}\left(y, E\right)\right) \Rightarrow \operatorname{convergent}\left(\operatorname{exp}\left(x\right) \cdot \operatorname{exp}\left(y\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.exponential_addition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three values are those of the exponential function on B, D and E, and meets(I, J) says that two intervals have a common point. The product at rational points is a convergent sequence of intervals, so the first part determines exp(x + y).

These are Omega.PowerSeries.exp_add_of_overlap and convergent_exp_mul.

**Theorem 1.3 (The addition formulas and the sum of the squares).**

$$\left({(\forall I, J, n, \left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \land \operatorname{inside}\left(I, D\right)\right) \land \operatorname{inside}\left(J, E\right)\right) \Rightarrow \left({(\forall K, \left(\left(\operatorname{ordered}\left(K\right) \land \operatorname{inside}\left(K, B\right)\right) \land \operatorname{meets}\left(K, I + J\right)\right) \Rightarrow \left(\operatorname{meets}\left(\operatorname{cos}\left(n, K\right), \operatorname{cos}\left(n, I\right) \cdot \operatorname{cos}\left(n, J\right) - \operatorname{sin}\left(n, I\right) \cdot \operatorname{sin}\left(n, J\right)\right) \land \operatorname{meets}\left(\operatorname{sin}\left(n, K\right), \operatorname{sin}\left(n, I\right) \cdot \operatorname{cos}\left(n, J\right) + \operatorname{cos}\left(n, I\right) \cdot \operatorname{sin}\left(n, J\right)\right)\right))} \land \left(\operatorname{meets}\left(I, J\right) \Rightarrow \operatorname{mem}\left(1, \operatorname{cos}\left(n, I\right) \cdot \operatorname{cos}\left(n, I\right) + \operatorname{sin}\left(n, J\right) \cdot \operatorname{sin}\left(n, J\right)\right)\right)\right))} \land {(\forall x, y, \left(\operatorname{mem}\left(x, D\right) \land \operatorname{mem}\left(y, E\right)\right) \Rightarrow \left(\operatorname{convergent}\left(\operatorname{cos}\left(x\right) \cdot \operatorname{cos}\left(y\right) - \operatorname{sin}\left(x\right) \cdot \operatorname{sin}\left(y\right)\right) \land \operatorname{convergent}\left(\operatorname{sin}\left(x\right) \cdot \operatorname{cos}\left(y\right) + \operatorname{cos}\left(x\right) \cdot \operatorname{sin}\left(y\right)\right)\right))}\right) \land {(\forall x, \left(\operatorname{mem}\left(x, D\right) \land \operatorname{mem}\left(x, E\right)\right) \Rightarrow \operatorname{convergent}\left(\operatorname{cos}\left(x\right) \cdot \operatorname{cos}\left(x\right) + \operatorname{sin}\left(x\right) \cdot \operatorname{sin}\left(x\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.trigonometric_identities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each value is taken on the domain that contains its argument, as in the preceding law. The right sides at rational points are convergent sequences of intervals, so these are equalities of numbers.

These are Omega.PowerSeries.cos_add_of_overlap, sin_add_of_overlap, cos_sin_square_of_overlap, convergent_cos_formula, convergent_sin_formula and convergent_cos_sin_square.

**Theorem 1.4 (The exponential function is positive).**

$${(\forall x, \operatorname{mem}\left(x, D\right) \Rightarrow \left(0 < \operatorname{floor}\left(x\right) \land {(\forall n, \operatorname{level}\left(D, x\right) \le n \Rightarrow \operatorname{floor}\left(x\right) \le \operatorname{lower}\left(\operatorname{exp}\left(x, n\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.exponential_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

floor(x) is a computed rational number and level(D, x) a computed natural number.

This is Omega.PowerSeries.exp_pos.

**Theorem 1.5 (The integral of the exponential function).**

$$\left(\operatorname{primitive}\left(exp, exp, D\right) \land {(\forall a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{integral}\left(exp, a, b\right), \operatorname{exp}\left(b\right) - \operatorname{exp}\left(a\right)\right))}\right) \land \left(\operatorname{ordered}\left(D\right) \Rightarrow {(\forall x, y, \left(\operatorname{dyadic}\left(x\right) \land \operatorname{dyadic}\left(y\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{between}\left(exp, x, y\right), \operatorname{increment}\left(exp, x, y\right)\right))}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.exponential_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

increment(G, x, y) is the value of G at y minus the value at x, where an endpoint outside D is first moved to the nearest point of D.

These are Omega.PowerSeries.primitive_exp, integral_exp and integralBetween_exp.

**Theorem 1.6 (The integrals of the sine and the cosine).**

$$\left(\left(\operatorname{primitive}\left(sin, cos, D\right) \land \operatorname{primitive}\left(-cos, sin, D\right)\right) \land {(\forall a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \left(\operatorname{overlap}\left(\operatorname{integral}\left(cos, a, b\right), \operatorname{sin}\left(b\right) - \operatorname{sin}\left(a\right)\right) \land \operatorname{overlap}\left(\operatorname{integral}\left(sin, a, b\right), \operatorname{cos}\left(a\right) - \operatorname{cos}\left(b\right)\right)\right))}\right) \land \left(\operatorname{ordered}\left(D\right) \Rightarrow {(\forall x, y, \left(\operatorname{dyadic}\left(x\right) \land \operatorname{dyadic}\left(y\right)\right) \Rightarrow \left(\operatorname{overlap}\left(\operatorname{between}\left(cos, x, y\right), \operatorname{increment}\left(sin, x, y\right)\right) \land \operatorname{overlap}\left(\operatorname{between}\left(sin, x, y\right), \operatorname{increment}\left(cos, y, x\right)\right)\right))}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.sine_cosine_integrals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second integral is the value of the cosine at the lower endpoint minus the value at the upper one.

These are Omega.PowerSeries.primitive_sin, primitive_neg_cos, integral_cos, integral_sin, integralBetween_cos and integralBetween_sin.

## References

- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.exponential_addition`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.exponential_integral`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.exponential_positive`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.partial_sums_in_values`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.sine_cosine_integrals`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine.trigonometric_identities`
