# Integrals of functions with irrational values

## Abstract

Functions on a rational interval whose values are sequences of rational intervals: values at real numbers, integrals as computed interval sequences, linearity, additivity and comparison by integrals.

A stream extension F on a rational interval D is a sequence of monotone interval maps F(n), each with values inside those of the preceding one, and a computed rate at which the values become narrow for narrow intervals and large n. The value F(p) at a rational point p of D is the sequence of the intervals F(n)([p, p]). It may have no rational member. inside(I, J) says that the interval I lies in J, and mem(x, I) that the number x lies in I.

dyadic(x) says that the intervals x(k) are ordered, nested and at most 2^-k wide, overlap(x, y) that x(k) and y(k) meet at every level k, and within(x, D) that all intervals x(k) lie in D. Real numbers are compared by overlap. late(x) reads x one level later, so that a sum of two such sequences is again at most 2^-k wide.

enc(F, a, b) is the sequence of enclosures of the integral from a to b: level n cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F(n) there. integral(F, a, b) reads these enclosures at computed levels.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Values at numbers given by intervals).**

$${(\forall F, x, \left(\operatorname{dyadic}\left(x\right) \land \operatorname{within}\left(x, D\right)\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{eval}\left(F, x\right)\right))} \land {(\forall F, G, x, y, \left(\left(\left(\left(\left({(\forall p, \operatorname{mem}\left(p, D\right) \Rightarrow \operatorname{overlap}\left(\operatorname{F}\left(p\right), \operatorname{G}\left(p\right)\right))} \land \operatorname{ordered}\left(x\right)\right) \land \operatorname{ordered}\left(y\right)\right) \land \operatorname{within}\left(x, D\right)\right) \land \operatorname{within}\left(y, D\right)\right) \land \operatorname{overlap}\left(x, y\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{along}\left(F, x\right), \operatorname{along}\left(G, y\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.values_at_streams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

along(F, x) is the sequence F(n)(x(n)), and eval(F, x) reads it at levels computed from the rate.

These are Omega.Integral.StreamExtension.isDyadic_eval and overlap_along.

**Theorem 1.2 (The integral is a sequence of intervals of stated width).**

$${(\forall F, a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{integral}\left(F, a, b\right)\right) \land \operatorname{nested}\left(\operatorname{enc}\left(F, a, b\right)\right)\right) \land {(\forall e, n, \left(0 < e \land \operatorname{level}\left(F, a, b, e\right) \le n\right) \Rightarrow \operatorname{width}\left(\operatorname{enc}\left(F, a, b, n\right)\right) \le e)}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.integral_is_interval_stream` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

level(F, a, b, e) is computed from the rate of F.

These are Omega.Integral.StreamExtension.isDyadic_integral, nested_enclosure and modulus_enclosure.

**Theorem 1.3 (The integral is linear up to overlap).**

$${(\forall F, G, a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{late}\left(\operatorname{integral}\left(F, a, b\right)\right) + \operatorname{late}\left(\operatorname{integral}\left(G, a, b\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{integral}\left(F + G, a, b\right), \operatorname{late}\left(\operatorname{integral}\left(F, a, b\right)\right) + \operatorname{late}\left(\operatorname{integral}\left(G, a, b\right)\right)\right)\right) \land {(\forall c, \operatorname{overlap}\left(\operatorname{integral}\left(c \cdot F, a, b\right), c \cdot \operatorname{integral}\left(F, a, b\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.integral_linear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factor c is a rational number of either sign.

These are Omega.Integral.StreamExtension.integral_add and integral_smul.

**Theorem 1.4 (The integral is additive in the interval).**

$${(\forall F, a, c, b, \left(\left(a \le c \land c \le b\right) \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \left(\operatorname{dyadic}\left(\operatorname{late}\left(\operatorname{integral}\left(F, a, c\right)\right) + \operatorname{late}\left(\operatorname{integral}\left(F, c, b\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{integral}\left(F, a, b\right), \operatorname{late}\left(\operatorname{integral}\left(F, a, c\right)\right) + \operatorname{late}\left(\operatorname{integral}\left(F, c, b\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.integral_additive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The point c is any rational number between a and b.

This is Omega.Integral.StreamExtension.integral_cut.

**Theorem 1.5 (The integrals over all subintervals compare the values).**

$${(\forall F, G, a, b, \left(\left(a < b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), E\right)\right) \Rightarrow \left(\left({(\forall x, \operatorname{mem}\left(x, \operatorname{interval}\left(a, b\right)\right) \Rightarrow \operatorname{atMost}\left(\operatorname{F}\left(x\right), \operatorname{G}\left(x\right)\right))} \Leftrightarrow {(\forall u, w, \left(\left(a \le u \land u \le w\right) \land w \le b\right) \Rightarrow \operatorname{atMost}\left(\operatorname{enc}\left(F, u, w\right), \operatorname{enc}\left(G, u, w\right)\right))}\right) \land \left({(\forall x, \operatorname{mem}\left(x, \operatorname{interval}\left(a, b\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{F}\left(x\right), \operatorname{G}\left(x\right)\right))} \Leftrightarrow {(\forall u, w, \left(\left(a \le u \land u \le w\right) \land w \le b\right) \Rightarrow \operatorname{overlap}\left(\operatorname{enc}\left(F, u, w\right), \operatorname{enc}\left(G, u, w\right)\right))}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.values_compared_by_integrals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

F is given on D and G on E. atMost(x, y) says that at every level the lower end of x is at most the upper end of y.

These are Omega.Integral.StreamExtension.value_le_iff_enclosure_le and overlap_value_iff.

**Theorem 1.6 (The case of rational values at rational points).**

$${(\forall G, a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{integral}\left(\operatorname{stream}\left(G\right), a, b\right), \operatorname{integral}\left(G, a, b\right)\right))} \land {(\forall F, {(\exists G, {(\forall x, \operatorname{mem}\left(x, D\right) \Rightarrow \operatorname{overlap}\left(\operatorname{F}\left(x\right), \operatorname{G}\left(x\right)\right))})} \Leftrightarrow {(\exists f, {(\forall x, n, \operatorname{mem}\left(x, D\right) \Rightarrow \operatorname{mem}\left(\operatorname{f}\left(x\right), \operatorname{F}\left(x, n\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.rational_valued_case` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

G runs through the interval extensions of functions with rational values at rational points, and stream(G) is G as a stream extension, with the same map at every level. f takes rational numbers to rational numbers.

These are Omega.Integral.StreamExtension.overlap_integral_ofExtension and exists_extension_iff.

## References

- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.integral_additive`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.integral_is_interval_stream`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.integral_linear`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.rational_valued_case`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.values_at_streams`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals.values_compared_by_integrals`
