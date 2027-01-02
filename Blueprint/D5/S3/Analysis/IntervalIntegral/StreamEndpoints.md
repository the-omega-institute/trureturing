# Integrals between numbers given by intervals

## Abstract

The fundamental theorem for functions with irrational values, and integrals whose endpoints are sequences of rational intervals in any order: dependence on the numbers only, additivity and linearity.

A stream extension F on a rational interval D is a sequence of monotone interval maps F(n), each with values inside those of the preceding one, and a computed rate at which the values become narrow for narrow intervals and large n. The value F(p) at a rational point p of D is the sequence of the intervals F(n)([p, p]). It may have no rational member. inside(I, J) says that the interval I lies in J, and mem(x, I) that the number x lies in I.

dyadic(x) says that the intervals x(k) are ordered, nested and at most 2^-k wide, overlap(x, y) that x(k) and y(k) meet at every level k, and within(x, D) that all intervals x(k) lie in D. Real numbers are compared by overlap. late(x) reads x one level later, so that a sum of two such sequences is again at most 2^-k wide.

enc(F, a, b) is the sequence of enclosures of the integral from a to b: level n cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F(n) there. integral(F, a, b) reads these enclosures at computed levels.

between(F, x, y) is the integral from x to y for two sequences of intervals, in whichever order the two numbers lie. An endpoint outside D is first moved to the nearest point of D. primitive(G, F, E) says that for rational x and y in E with x at most y the difference G(y) - G(x) overlaps (y - x) F([x, y]) at every level.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The fundamental theorem for rational endpoints).**

$${(\forall F, G, E, \left(\operatorname{inside}\left(E, D\right) \land {(\forall x, \operatorname{mem}\left(x, E\right) \Rightarrow \operatorname{convergent}\left(\operatorname{G}\left(x\right)\right))}\right) \Rightarrow \left(\operatorname{primitive}\left(G, F, E\right) \Leftrightarrow {(\forall x, y, \left(x \le y \land \operatorname{inside}\left(\operatorname{interval}\left(x, y\right), E\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{enc}\left(F, x, y\right), \operatorname{G}\left(y\right) - \operatorname{G}\left(x\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.primitive_iff_integral_differences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

G assigns a sequence of intervals to every rational number, and convergent says that the intervals are ordered and nested with widths that tend to zero.

This is Omega.Integral.StreamExtension.primitive_iff.

**Theorem 1.2 (Two primitives differ by a constant).**

$${(\forall F, G, H, E, p, q, \left(\left(\left(\left(\left(\operatorname{inside}\left(E, D\right) \land {(\forall x, \operatorname{mem}\left(x, E\right) \Rightarrow \left(\operatorname{convergent}\left(\operatorname{G}\left(x\right)\right) \land \operatorname{convergent}\left(\operatorname{H}\left(x\right)\right)\right))}\right) \land \operatorname{primitive}\left(G, F, E\right)\right) \land \operatorname{primitive}\left(H, F, E\right)\right) \land \operatorname{mem}\left(p, E\right)\right) \land \operatorname{mem}\left(q, E\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{G}\left(q\right) - \operatorname{H}\left(q\right), \operatorname{G}\left(p\right) - \operatorname{H}\left(p\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.primitives_differ_by_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

G and H assign sequences of intervals to the rational numbers. The two differences are convergent, so the overlap means that they are the same number. The case in which H is the indefinite integral determines every primitive up to a constant.

This combines Omega.Integral.StreamExtension.overlap_indefinite_primitive for G and for H.

**Theorem 1.3 (The indefinite integral and its derivative).**

$${(\forall F, \left({(\forall x, \operatorname{mem}\left(x, D\right) \Rightarrow \operatorname{overlap}\left(\operatorname{enc}\left(F, \operatorname{lower}\left(D\right), x\right), \operatorname{indefinite}\left(F, x\right)\right))} \land \operatorname{primitive}\left(\operatorname{indefinite}\left(F\right), F, D\right)\right) \land {(\forall e, x, y, n, \left(\left(\left(\left(0 < e \land \operatorname{mem}\left(x, D\right)\right) \land \operatorname{mem}\left(y, D\right)\right) \land \operatorname{abs}\left(x - y\right) \le \operatorname{precision}\left(F, e\right)\right) \land \operatorname{stage}\left(F, e\right) \le n\right) \Rightarrow \left(\left(\left(\operatorname{width}\left(\operatorname{F}\left(n, \operatorname{hull}\left(x, y\right)\right)\right) \le e \land \operatorname{inside}\left(\operatorname{F}\left(x, n\right), \operatorname{F}\left(n, \operatorname{hull}\left(x, y\right)\right)\right)\right) \land \operatorname{inside}\left(\operatorname{F}\left(y, n\right), \operatorname{F}\left(n, \operatorname{hull}\left(x, y\right)\right)\right)\right) \land \operatorname{meets}\left(\operatorname{indefinite}\left(F, y, n\right) - \operatorname{indefinite}\left(F, x, n\right), \left(y - x\right) \cdot \operatorname{F}\left(n, \operatorname{hull}\left(x, y\right)\right)\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.indefinite_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

hull(x, y) is the interval between x and y, and meets(I, J) says that two intervals have a common point. precision(F, e) and stage(F, e) are the two parts of the rate of F. The derivative of the indefinite integral is F with this rate.

These are Omega.Integral.StreamExtension.overlap_indefinite, primitive_indefinite and derivative_indefinite.

**Theorem 1.4 (The integral between two numbers given by intervals).**

$${(\forall F, \operatorname{ordered}\left(D\right) \Rightarrow \left({(\forall x, y, \left(\operatorname{dyadic}\left(x\right) \land \operatorname{dyadic}\left(y\right)\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{between}\left(F, x, y\right)\right))} \land {(\forall a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{between}\left(F, \operatorname{const}\left(a\right), \operatorname{const}\left(b\right)\right), \operatorname{integral}\left(F, a, b\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.integral_between_streams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

const(a) is the constant sequence of the intervals [a, a].

These are Omega.Integral.StreamExtension.isDyadic_integralBetween and overlap_integralBetween_const.

**Theorem 1.5 (The integral depends only on the numbers).**

$${(\forall F, G, x, u, y, w, \left(\left(\left(\left(\left(\left(\left(\operatorname{ordered}\left(D\right) \land {(\forall p, \operatorname{mem}\left(p, D\right) \Rightarrow \operatorname{overlap}\left(\operatorname{F}\left(p\right), \operatorname{G}\left(p\right)\right))}\right) \land \operatorname{dyadic}\left(x\right)\right) \land \operatorname{dyadic}\left(u\right)\right) \land \operatorname{dyadic}\left(y\right)\right) \land \operatorname{dyadic}\left(w\right)\right) \land \operatorname{overlap}\left(x, u\right)\right) \land \operatorname{overlap}\left(y, w\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{between}\left(F, x, y\right), \operatorname{between}\left(G, u, w\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.between_streams_depends_on_numbers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Integral.StreamExtension.overlap_between.

**Theorem 1.6 (Additivity for endpoints in any order).**

$${(\forall F, x, y, z, \left(\left(\left(\operatorname{ordered}\left(D\right) \land \operatorname{dyadic}\left(x\right)\right) \land \operatorname{dyadic}\left(y\right)\right) \land \operatorname{dyadic}\left(z\right)\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{late}\left(\operatorname{between}\left(F, x, y\right)\right) + \operatorname{late}\left(\operatorname{between}\left(F, y, z\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{between}\left(F, x, z\right), \operatorname{late}\left(\operatorname{between}\left(F, x, y\right)\right) + \operatorname{late}\left(\operatorname{between}\left(F, y, z\right)\right)\right)\right) \land \operatorname{same}\left(\operatorname{between}\left(F, y, x\right), -\operatorname{between}\left(F, x, y\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.between_streams_additive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

same(x, y) says that the intervals of the two sequences have equal ends at every level.

These are Omega.Integral.StreamExtension.integralBetween_add and integralBetween_swap.

**Theorem 1.7 (Linearity for endpoints given by intervals).**

$${(\forall F, G, x, y, \left(\left(\operatorname{ordered}\left(D\right) \land \operatorname{dyadic}\left(x\right)\right) \land \operatorname{dyadic}\left(y\right)\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{late}\left(\operatorname{between}\left(F, x, y\right)\right) + \operatorname{late}\left(\operatorname{between}\left(G, x, y\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{between}\left(F + G, x, y\right), \operatorname{late}\left(\operatorname{between}\left(F, x, y\right)\right) + \operatorname{late}\left(\operatorname{between}\left(G, x, y\right)\right)\right)\right) \land {(\forall c, \operatorname{overlap}\left(\operatorname{between}\left(c \cdot F, x, y\right), c \cdot \operatorname{between}\left(F, x, y\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.between_streams_linear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factor c is a rational number of either sign.

These are Omega.Integral.StreamExtension.integralBetween_sum and integralBetween_smul.

**Theorem 1.8 (The fundamental theorem for endpoints given by intervals).**

$${(\forall F, G, x, y, \left(\left(\left(\operatorname{ordered}\left(D\right) \land \operatorname{primitive}\left(G, F, D\right)\right) \land \operatorname{dyadic}\left(x\right)\right) \land \operatorname{dyadic}\left(y\right)\right) \Rightarrow \left(\operatorname{dyadic}\left(\operatorname{increment}\left(G, x, y\right)\right) \land \operatorname{overlap}\left(\operatorname{between}\left(F, x, y\right), \operatorname{increment}\left(G, x, y\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.between_streams_primitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

increment(G, x, y) is the value of G at y minus the value at x, where an endpoint outside D is first moved to the nearest point of D.

This is Omega.Integral.StreamExtension.integralBetween_primitive.

## References

- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.between_streams_additive`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.between_streams_depends_on_numbers`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.between_streams_linear`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.between_streams_primitive`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.indefinite_integral`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.integral_between_streams`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.primitive_iff_integral_differences`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamEndpoints.primitives_differ_by_constant`
