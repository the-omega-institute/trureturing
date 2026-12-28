# Zeros of rational polynomials by halving

## Abstract

Halving an interval [l, r] encloses a zero of a rational polynomial in nested rational intervals of width exactly (r-l)/2^k, and all enclosures inside an interval on which the derivative keeps one strict sign overlap.

A polynomial p is a finite list of rational coefficients. rises(p, I) says that p is at most zero at the lower and at least zero at the upper end of I, and changes(p, I) that p or -p rises. halve(p, I) starts with I and keeps at every step a half in which p still changes its sign, and halve(p, I, k) is its interval at level k. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide.

For x^2 - t x + d let disc(t, d) = t^2 - 4d. pair(t, d, S, U) says that S and U are ordered intervals at or below and at or above t/2, and that the polynomial falls through zero across S and rises through zero across U. No real number is constructed.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Halving encloses a zero).**

$${(\forall p, I, \left(\left(\operatorname{lower}\left(I\right) \le \operatorname{upper}\left(I\right) \land \operatorname{val}\left(p, \operatorname{lower}\left(I\right)\right) \le 0\right) \land 0 \le \operatorname{val}\left(p, \operatorname{upper}\left(I\right)\right)\right) \Rightarrow \left(\left(\left(\operatorname{ordered}\left(\operatorname{halve}\left(p, I\right)\right) \land \operatorname{nested}\left(\operatorname{halve}\left(p, I\right)\right)\right) \land {(\forall k, \left(\operatorname{width}\left(\operatorname{halve}\left(p, I, k\right)\right) = \frac{\operatorname{width}\left(I\right)}{2^{k}} \land \operatorname{rises}\left(p, \operatorname{halve}\left(p, I, k\right)\right)\right) \land \operatorname{mem}\left(0, \operatorname{horner}\left(p, \operatorname{halve}\left(p, I, k\right)\right)\right))}\right) \land {(\forall s, \operatorname{width}\left(I\right) \le 2^{s} \Rightarrow \operatorname{dyadic}\left(\operatorname{later}\left(s, \operatorname{halve}\left(p, I\right)\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialZeros.halving_encloses_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

horner(p, I) is the interval value of p in nested form. If the value at the centre is zero, the halving keeps going with one half.

These are Omega.RatioInterval.Sequence.polynomial_enclosure and isDyadic_bisect.

**Theorem 1.2 (Two enclosures of a zero overlap).**

$${(\forall p, K, \left({(\forall z, \operatorname{mem}\left(z, K\right) \Rightarrow 0 < \operatorname{der}\left(1, p, z\right))} \lor {(\forall z, \operatorname{mem}\left(z, K\right) \Rightarrow \operatorname{der}\left(1, p, z\right) < 0)}\right) \Rightarrow {(\forall I, J, \left(\left(\left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \land \operatorname{inside}\left(I, K\right)\right) \land \operatorname{inside}\left(J, K\right)\right) \land \operatorname{changes}\left(p, I\right)\right) \land \operatorname{changes}\left(p, J\right)\right) \Rightarrow {(\forall k, m, \operatorname{overlap}\left(\operatorname{I}\left(k\right), \operatorname{J}\left(m\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialZeros.zero_enclosures_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

der(1, p, z) is the derivative at the rational point z. For a sequence I, ordered(I), inside(I, K) and changes(p, I) hold at every level. No level has to be matched with another one.

This is Omega.RatioInterval.Sequence.enclosures_overlap_of_derivativeAt.

**Theorem 1.3 (The two zeros of a quadratic polynomial).**

$${(\forall t, d, \left(\left(\left(0 \le \operatorname{disc}\left(t, d\right) \Leftrightarrow {(\exists I, \operatorname{changes}\left(\operatorname{quad}\left(t, d\right), I\right))}\right) \land \left(0 \le \operatorname{disc}\left(t, d\right) \Rightarrow {(\forall k, m, \operatorname{pair}\left(t, d, \operatorname{low}\left(t, d, k\right), \operatorname{high}\left(t, d, m\right)\right))}\right)\right) \land {(\forall k, \operatorname{width}\left(\operatorname{low}\left(t, d, k\right)\right) = \frac{1 + \operatorname{disc}\left(t, d\right)}{2^{k + 1}} \land \operatorname{width}\left(\operatorname{high}\left(t, d, k\right)\right) = \frac{1 + \operatorname{disc}\left(t, d\right)}{2^{k + 1}})}\right) \land {(\forall S, U, \operatorname{pair}\left(t, d, S, U\right) \Rightarrow \left(\operatorname{overlap}\left(S + U, t\right) \land \operatorname{overlap}\left(S \cdot U, d\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialZeros.quadratic_zeros` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

quad(t, d) is the polynomial x^2 - t x + d. low(t, d, k) and high(t, d, m) are the halvings of intervals of width (1 + disc(t, d))/2 next to t/2.

These are Omega.RatioInterval.Quadratic.discriminant_nonneg_iff, pair_roots, width_roots, Pair.overlap_add and Pair.overlap_mul.

**Theorem 1.4 (When the two zeros separate).**

$${(\forall t, d, S, U, \operatorname{pair}\left(t, d, S, U\right) \Rightarrow \left(\operatorname{disc}\left(t, d\right) \ne 0 \Leftrightarrow {(\forall k, m, \left(\operatorname{sep}\left(t, d, S, U\right) \le k \land \operatorname{sep}\left(t, d, S, U\right) \le m\right) \Rightarrow \operatorname{upper}\left(\operatorname{halve}\left(\operatorname{quad}\left(t, d\right), S, k\right)\right) < \operatorname{lower}\left(\operatorname{halve}\left(\operatorname{quad}\left(t, d\right), U, m\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialZeros.quadratic_zeros_separate_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

sep(t, d, S, U) is a number of steps computed from the discriminant and the widths of S and U. S is halved for the negated polynomial, which rises across S.

This is Omega.RatioInterval.Quadratic.Pair.separated_iff.

**Theorem 1.5 (Enclosures of the same zero overlap).**

$${(\forall t, d, I, J, \left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{ordered}\left(J\right)\right) \land \operatorname{changes}\left(\operatorname{quad}\left(t, d\right), I\right)\right) \land \operatorname{changes}\left(\operatorname{quad}\left(t, d\right), J\right)\right) \Rightarrow \left(\left(\left(t \le 2 \cdot \operatorname{lower}\left(I\right) \land t \le 2 \cdot \operatorname{lower}\left(J\right)\right) \Rightarrow \operatorname{overlap}\left(I, J\right)\right) \land \left(\left(2 \cdot \operatorname{upper}\left(I\right) \le t \land 2 \cdot \operatorname{upper}\left(J\right) \le t\right) \Rightarrow \operatorname{overlap}\left(I, J\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PolynomialZeros.quadratic_enclosures_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two clauses concern the greater and the smaller zero.

These are Omega.RatioInterval.Quadratic.overlap_above and overlap_below.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialZeros.halving_encloses_zero`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialZeros.quadratic_enclosures_overlap`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialZeros.quadratic_zeros`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialZeros.quadratic_zeros_separate_iff`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PolynomialZeros.zero_enclosures_overlap`
