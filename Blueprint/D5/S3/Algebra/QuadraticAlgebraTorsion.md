# Elements of finite order in a quadratic algebra

## Abstract

An element of finite order in a quadratic algebra has order 1, 2, 3, 4 or 6, and its norm and trace determine the order. This holds over every torsion-free commutative ring in which the integers are integrally closed.

Let R be a commutative ring and Q the quadratic algebra with basis 1, ω and ω² = a + bω. An element z = x + yω has trace 2x + by and norm x² + bxy - ay², and it satisfies z² = tz - n with t its trace and n its norm. The discriminant is D = b² + 4a, and y²D = t² - 4n.

The ring R is called torsion-free when mx = 0 with a nonzero integer m forces x = 0. The integers are integrally closed in R when every element of R that is a root of a monic integer polynomial is an integer. The rational numbers, the integers and polynomial rings over either of them have both properties. The algebra Q may be a field, may split, or may contain nilpotent elements.

For the rational numbers and norm one this is the algebraic form of the classical crystallographic restriction in the plane, where the only possible orders of a lattice rotation are 1, 2, 3, 4 and 6.

**Theorem 1.1 (Integral trace and norm).**

Lean statement: `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_trace_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_trace_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let R be torsion-free, and let z have trace t and norm n for integers t and n. Then z has finite order if and only if z = 1, or z = -1, or n = -1 and t = 0, or n = 1 and t is one of -1, 0, 1. Nothing further is assumed about R.

The norm of an element of finite order is an integer with a power equal to 1, so n is 1 or -1. Let n = 1 and suppose that t has absolute value at least 2. By induction every power of z with positive exponent equals uz - v for integers u and v with |v| < |u|: multiplying by z replaces the pair by ut - v and u, and |ut - v| is at least 2|u| - |v|, which exceeds |u|. If such a power is 1, the ω-coordinate gives uy = 0 with u nonzero, so y = 0. Then z is the scalar x with 2x = t and x² = 1, which leaves t = 2 or t = -2 and z = 1 or z = -1.

Let n = -1. The square of z has norm 1 and trace t² + 2, so its ω-coordinate ty vanishes. If t is nonzero then y = 0 and x² = -1 with 2x = t, which would make t² = -4. Hence t = 0.

In the listed cases the relation z² = tz - n gives z² = 1 for n = -1 and t = 0, and z³ = 1, z⁴ = 1, z⁶ = 1 for n = 1 and t = -1, 0, 1.

Torsion-freeness is needed. If 2x = 0 for a nonzero x of R and ω² = 0, then z = 1 + xω satisfies z² = 1 and has norm 1 and trace 2, and z differs from 1.

**Theorem 1.2 (The classification).**

Lean statement: `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let R be torsion-free and let the integers be integrally closed in R. For all a and b in R and every z in Q, the element z has finite order if and only if z = 1, or z = -1, or z has norm -1 and trace 0, or z has norm 1 and trace -1, 0 or 1.

If a positive power of z is 1, the same power of the conjugate of z is 1. Both elements are therefore integral over the integers, and so are their sum and product, which are the trace and the norm of z. By assumption the trace and the norm are integers, and the previous theorem applies.

Integral closedness is needed. If R contains an element τ with τ² + τ = 1 and ω² = -1 + τω, then ω has norm 1, trace τ and order 5.

**Theorem 1.3 (The order from norm and trace).**

Lean statement: `D5/S3/Algebra/QuadraticAlgebraTorsion.orderOf_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticAlgebraTorsion.orderOf_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same assumptions on R, every z in Q has the following properties. The order of z is 2 if and only if z = -1 or z has norm -1 and trace 0. It is 3 if and only if z has norm 1 and trace -1. It is 4 if and only if z has norm 1 and trace 0. It is 6 if and only if z has norm 1 and trace 1. The order is always 1, 2, 3, 4, 6 or infinite, where Lean records infinite order as 0.

The relation z² = tz - n gives the power equal to 1 in each case. A smaller order is excluded because z would then be an integer of the wrong trace, or 2 would vanish in Q.

**Theorem 1.4 (The discriminant decides which orders occur).**

Lean statement: `D5/S3/Algebra/QuadraticAlgebraTorsion.exists_orderOf_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticAlgebraTorsion.exists_orderOf_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a field in which the integers are integrally closed, let a and b be elements of K, and let D = b² + 4a. The algebra contains an element of order 4 if and only if -D = s² for some nonzero s in K. It contains an element of order 3 if and only if -3D = s² for some nonzero s in K, and the same condition characterizes the existence of an element of order 6. It contains an element of order 2 other than -1 if and only if D = s² for some nonzero s in K.

The identity y²D = t² - 4n gives y²D = -4 for order 4, y²D = -3 for orders 3 and 6, and y²D = 4 for an element of order 2 other than -1. Dividing by y² produces the required square root. In the other direction, a square root s determines y as 2/s or 3/s, the prescribed trace determines x, and the same identity gives the norm.

At D = 0 no condition holds, so 1 and -1 are the only elements of finite order. A field containing a square root i of -1 shows that integral closedness is needed: the scalar i has order 4 for every D.

**Theorem 1.5 (All elements of finite order when -D is a square).**

Lean statement: `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_sq_eq_neg_discr`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_sq_eq_neg_discr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a field in which the integers are integrally closed, and let s in K be nonzero with s² = -D. An element of Q has finite order if and only if it is 1, -1, J or -J, where J has coordinates x = -b/s and y = 2/s, that is J = (2ω - b)/s.

Norm 1 and trace 0 give (sy)² = 4, hence y = 2/s or y = -2/s, and the trace gives x. The remaining cases of the classification would give (sy)² = 3 or (sy)² = -4. An element of K whose square is an integer is itself an integer, and neither 3 nor -4 is the square of an integer.

For the rational numbers with a = -1, b = 0 and s = 2 the algebra is the field of Gaussian rationals and J = ω. The elements of finite order are 1, -1, ω and -ω, so every other rational point of the unit circle has infinite order.

**Theorem 1.6 (All elements of finite order when -3D is a square).**

Lean statement: `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a field in which the integers are integrally closed, and let s in K be nonzero with s² = -3D. An element z of Q has finite order if and only if z = 1, or z = -1, or the trace of z is 1 or -1 and its ω-coordinate is 3/s or -3/s. The last alternative describes four elements, because trace and ω-coordinate determine z.

Trace 1 or -1 with norm 1 gives (sy)² = 9. The other cases of the classification would give (sy)² = 12 or (sy)² = -12, and neither is the square of an integer. Conversely y = 3/s or y = -3/s gives y²D = -3, and a trace of square 1 then forces norm 1.

## References

- Truth anchor: `D5/S3/Algebra/QuadraticAlgebraTorsion.exists_orderOf_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_sq_eq_neg_discr`
- Truth anchor: `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr`
- Truth anchor: `D5/S3/Algebra/QuadraticAlgebraTorsion.isOfFinOrder_iff_of_trace_norm`
- Truth anchor: `D5/S3/Algebra/QuadraticAlgebraTorsion.orderOf_classification`
