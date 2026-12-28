# The integral of an interval extension

## Abstract

The integral of an interval extension is a nested stream of rational intervals with a computed rate, and it is monotone, linear and additive up to overlap.

An interval extension F on an interval D sends ordered rational intervals inside D to ordered rational intervals and smaller inputs to smaller values. It has a rate, which gives for every rational e > 0 a positive width such that inputs of at most that width have values of width at most e.

enc(F, a, b, n) cuts [a, b] into 2^n equal pieces and adds the length of a piece times the value of F there. integral(F, a, b) reads these enclosures at computed levels. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide, overlap(I, J) that they overlap at every level, and later(I) reads I one level later. at(F, x) is the value of F at [x, x].

Functions with irrational values at rational points are not covered. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The enclosures are nested and their width is bounded).**

$${(\forall F, a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \left(\operatorname{nested}\left(\operatorname{enc}\left(F, a, b\right)\right) \land {(\forall M, \operatorname{linearWidth}\left(F, M\right) \Rightarrow {(\forall n, \operatorname{width}\left(\operatorname{enc}\left(F, a, b, n\right)\right) \le \frac{M \cdot \left(b - a\right)^{2}}{2^{n}})})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.enclosures_nested_and_narrow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

linearWidth(F, M) says that for ordered intervals inside D the width of F is at most M times the width of the interval.

These are Omega.Integral.nested_enclosure and abs_width_enclosure_le_factor.

**Theorem 1.2 (The integral is an interval stream).**

$${(\forall F, a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \left(\operatorname{dyadic}\left(\operatorname{integral}\left(F, a, b\right)\right) \land \operatorname{modulus}\left(\operatorname{level}\left(F, a, b\right), \operatorname{enc}\left(F, a, b\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_is_interval_stream` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

level(F, a, b) computes from the rate of F a number of halvings for every rational error.

These are Omega.Integral.isDyadic_integral and modulus_enclosure.

**Theorem 1.3 (The function of an interval extension).**

$${(\forall F, x, \operatorname{inside}\left(\operatorname{interval}\left(x, x\right), D\right) \Rightarrow \operatorname{at}\left(F, x\right) = \operatorname{interval}\left(\operatorname{lower}\left(\operatorname{at}\left(F, x\right)\right), \operatorname{lower}\left(\operatorname{at}\left(F, x\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.extension_has_rational_point_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

So an interval extension exists only for a function that has rational values at the rational points of D.

This is Omega.Integral.Extension.same_point.

**Theorem 1.4 (The integral is monotone).**

$${(\forall F, G, f, g, a, b, \left(\left(\left(\left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \land \operatorname{extends}\left(F, f, a, b\right)\right) \land \operatorname{extends}\left(G, g, a, b\right)\right) \land {(\forall x, \left(a \le x \land x \le b\right) \Rightarrow \operatorname{f}\left(x\right) \le \operatorname{g}\left(x\right))}\right) \Rightarrow {(\forall k, m, \operatorname{lower}\left(\operatorname{integral}\left(F, a, b\right), k\right) \le \operatorname{upper}\left(\operatorname{integral}\left(G, a, b\right), m\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_monotone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

extends(F, f, a, b) says that F contains the value f(x) at every rational x between a and b.

This is Omega.Integral.integral_mono.

**Theorem 1.5 (The integral depends on the function only).**

$${(\forall F, G, f, a, b, \left(\left(\left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \land \operatorname{extends}\left(F, f, a, b\right)\right) \land \operatorname{extends}\left(G, f, a, b\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{integral}\left(F, a, b\right), \operatorname{integral}\left(G, a, b\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_depends_on_point_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

extends(F, f, a, b) says that F contains the value f(x) at every rational x between a and b.

This is Omega.Integral.integral_unique.

**Theorem 1.6 (The integral is linear).**

$${(\forall F, G, a, b, \left(a \le b \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{later}\left(\operatorname{integral}\left(F, a, b\right)\right) + \operatorname{later}\left(\operatorname{integral}\left(G, a, b\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{integral}\left(F + G, a, b\right), \operatorname{later}\left(\operatorname{integral}\left(F, a, b\right)\right) + \operatorname{later}\left(\operatorname{integral}\left(G, a, b\right)\right)\right)\right) \land {(\forall c, \operatorname{overlap}\left(\operatorname{integral}\left(c \cdot F, a, b\right), c \cdot \operatorname{integral}\left(F, a, b\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_linear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sums and multiples of sequences are formed at every level. The number c is rational and may be negative.

These are Omega.Integral.integral_add and integral_smul.

**Theorem 1.7 (The integral is additive).**

$${(\forall F, a, c, b, \left(\left(a \le c \land c \le b\right) \land \operatorname{inside}\left(\operatorname{interval}\left(a, b\right), D\right)\right) \Rightarrow \left(\operatorname{dyadic}\left(\operatorname{later}\left(\operatorname{integral}\left(F, a, c\right)\right) + \operatorname{later}\left(\operatorname{integral}\left(F, c, b\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{integral}\left(F, a, b\right), \operatorname{later}\left(\operatorname{integral}\left(F, a, c\right)\right) + \operatorname{later}\left(\operatorname{integral}\left(F, c, b\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_additive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cut point c is rational and may agree with a or b.

This is Omega.Integral.integral_cut.

## References

- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.enclosures_nested_and_narrow`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.extension_has_rational_point_values`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_additive`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_depends_on_point_values`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_is_interval_stream`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_linear`
- Truth anchor: `D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals.integral_monotone`
