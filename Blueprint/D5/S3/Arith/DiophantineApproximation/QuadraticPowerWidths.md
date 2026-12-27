# Widths of the intervals between quadratic power fractions

## Abstract

Exact widths, sharp bounds and the 2^-k rate for the intervals of powers of a + b√D.

For natural numbers D, a and b write (a + b√D)^(k+1) = p(k) + q(k)√D with natural numbers p(k) and q(k). At level k the interval W(k) runs from the smaller to the larger of the two ratios p(k)/q(k) and p(k+1)/q(k+1). Ratios are exact and are compared by value. The sequence W is dyadic when it is ordered and nested and the width of W(k) is at most 2^-k at every level k.

The natural number c with a² + c = Db² is assumed to be positive, and so is a. The recurrence of p and q, the nesting of the fractions and the bounds for the products q(k)q(k+1) are the subject of the module on the intervals of quadratic powers; here the widths are statements about ratios.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Nested intervals with exact widths around the root).**

$${(\forall D, a, b, c, \left(\left(a^{2} + c = D \cdot b^{2} \land 0 < a\right) \land 0 < c\right) \Rightarrow \left(\left(\operatorname{ordered}\left(W\right) \land \operatorname{nested}\left(W\right)\right) \land {(\forall k, \left(\operatorname{width}\left(\operatorname{W}\left(k\right)\right) = \frac{b \cdot c^{k + 1}}{\operatorname{q}\left(k\right) \cdot \operatorname{q}\left(k + 1\right)} \land \operatorname{lower}\left(W, k\right)^{2} \le D\right) \land D \le \operatorname{upper}\left(W, k\right)^{2})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.nested_with_exact_widths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The last two inequalities say that the product of W(k) with itself overlaps the interval [D, D], which is how the Lean statement expresses that D lies between the squares of the endpoints.

These are Omega.RatioInterval.QuadraticPowers.ordered_interval, nested_interval, width_interval and overlap_square.

**Theorem 1.2 (A sharp upper bound for the widths).**

$${(\forall D, a, b, c, k, \left(\left(a^{2} + c = D \cdot b^{2} \land 0 < a\right) \land 0 < c\right) \Rightarrow \left(\operatorname{width}\left(\operatorname{W}\left(k\right)\right) \le \frac{c^{k + 1}}{2 \cdot a \cdot b \cdot \left(4 \cdot a^{2} + c\right)^{k}} \land \left(\operatorname{width}\left(\operatorname{W}\left(k\right)\right) = \frac{c^{k + 1}}{2 \cdot a \cdot b \cdot \left(4 \cdot a^{2} + c\right)^{k}} \Leftrightarrow k \le 1\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.width_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality holds exactly at the levels 0 and 1. The bound is the product of c/(2ab) and the k-th power of c/(4a² + c), which is smaller than one because a > 0.

This is Omega.RatioInterval.QuadraticPowers.width_interval_le.

**Theorem 1.3 (A sharp lower bound for the widths).**

$${(\forall D, a, b, c, k, \left(\left(a^{2} + c = D \cdot b^{2} \land 0 < a\right) \land 0 < c\right) \Rightarrow \left(\frac{c^{k + 2}}{2 \cdot a \cdot b \cdot \left(4 \cdot a^{2} + c\right) \cdot \left(4 \cdot a^{2} + 2 \cdot c\right)^{k}} \le \operatorname{width}\left(\operatorname{W}\left(k + 1\right)\right) \land \left(\frac{c^{k + 2}}{2 \cdot a \cdot b \cdot \left(4 \cdot a^{2} + c\right) \cdot \left(4 \cdot a^{2} + 2 \cdot c\right)^{k}} = \operatorname{width}\left(\operatorname{W}\left(k + 1\right)\right) \Leftrightarrow k \le 1\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.width_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality holds exactly at the levels 1 and 2 of W. The bound is the product of c²/(2ab(4a² + c)) and the k-th power of c/(4a² + 2c).

This is Omega.RatioInterval.QuadraticPowers.le_width_interval.

**Theorem 1.4 (When all widths are at most 2^-k).**

$${(\forall D, a, b, c, \left(\left(a^{2} + c = D \cdot b^{2} \land 0 < a\right) \land 0 < c\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(W\right) \Leftrightarrow \left(c \le 2 \cdot a \cdot b \land c^{2} \le a \cdot b \cdot \left(4 \cdot a^{2} + c\right)\right)\right) \land \left(2 \le D \Rightarrow \left(\operatorname{dyadic}\left(W\right) \Leftrightarrow c \le 2 \cdot a \cdot b\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.dyadic_rate_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two inequalities say that the widths at the levels 0 and 1 are at most 1 and 1/2. For D ≥ 2 the first of them implies the second.

These are Omega.RatioInterval.QuadraticPowers.isDyadic_interval_iff_bounds and isDyadic_interval_iff.

**Theorem 1.5 (The endpoint has the least denominator).**

$${(\forall D, a, b, k, \left(a^{2} + 1 = D \cdot b^{2} \land 0 < a\right) \Rightarrow \left({(\forall r, \operatorname{mem}\left(r, \operatorname{W}\left(k\right)\right) \Rightarrow \operatorname{q}\left(k\right) \le \operatorname{den}\left(r\right))} \land \operatorname{mem}\left(\frac{\operatorname{p}\left(k\right)}{\operatorname{q}\left(k\right)}, \operatorname{W}\left(k\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.least_denominator_in_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here r is any fraction with positive denominator den(r), not necessarily in lowest terms, and mem says that a ratio lies between the endpoints, which are included.

These are Omega.RatioInterval.QuadraticPowers.denominator_le_of_mem and fraction_mem.

## References

- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.dyadic_rate_iff`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.least_denominator_in_interval`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.nested_with_exact_widths`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.width_lower_bound`
- Truth anchor: `D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths.width_upper_bound`
