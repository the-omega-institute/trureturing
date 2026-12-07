# Primitivity of shifted A248667 numerators

## Abstract

A prime-divisor criterion for primitive integer-shifted A248667 numerators.

**Definition 1.1 (The shifted numerator).**

$$\forall n \in \mathbb{N},\; \forall r \in \mathbb{Z},\; \operatorname{shiftedNumerator}\left(n, r\right) = \operatorname{comp}\left(\operatorname{Q}\left((1: \mathbb{Z}), n - 1\right), \operatorname{C}\left((n: \mathbb{Z})\right) \cdot X + \operatorname{C}\left(r\right)\right)$$

*Formalization.* `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling; Mikhail Kurkov (2014). *OEIS A248667: primitive numerator polynomials and Kurkov's composite-term conjecture*. URL: <https://oeis.org/A248667>.

*Commentary.*

The full-denominator numerator from OEIS A248667 is given by the recurrence Q(1,0)=1 and Q(1,j+1)=(X+j+1)Q(1,j)+1 after substituting X=nx. Here the substituted argument is nx+r, with arbitrary integer r. The index n is natural and the subtraction n-1 is natural subtraction.

**Theorem 1.2 (Reduction at a positive divisor).**

$$\forall n \in \mathbb{N},\; \forall d \in \mathbb{N},\; 0 < n \Rightarrow \left(0 < d \Rightarrow \left(d \mid n \Rightarrow \left(\forall r \in \mathbb{Z},\; \operatorname{map}\left(\operatorname{intCastRingHom}\left(\operatorname{ZMod}\left(d\right)\right), \operatorname{shiftedNumerator}\left(n, r\right)\right) = \operatorname{C}\left((\operatorname{T}\left(\operatorname{toNat}\left(\operatorname{emod}\left(r - 1, (d: \mathbb{Z})\right)\right)\right): \operatorname{ZMod}\left(d\right))\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator_map_eq_C` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling; Mikhail Kurkov (2014). *OEIS A248667: primitive numerator polynomials and Kurkov's composite-term conjecture*. URL: <https://oeis.org/A248667>.

*Commentary.*

Let d be a positive divisor of the positive index n. Set s to the Euclidean remainder of r-1 modulo d, taken as a natural number, and b=n-1-s. The bounds 0<=s<d<=n ensure b+s=n-1. Modulo d the indeterminate disappears from nx+r and r+b is zero. The recurrence at index b is one (also when b=0). The successive multipliers at indices b+1 through b+s reduce to 1 through s. Consequently the polynomial reduces to the constant represented by T(s), where T(0)=1 and T(j+1)=(j+1)T(j)+1. This is the factorial-sum sequence F in the criterion. The reduction applies to all positive divisors, including one.

**Theorem 1.3 (Exact prime-divisor criterion).**

$$\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(\forall r \in \mathbb{Z},\; \operatorname{IsPrimitive}\left(\operatorname{shiftedNumerator}\left(n, r\right)\right) \Leftrightarrow \left(\forall p \in \mathbb{N},\; \operatorname{Prime}\left(p\right) \Rightarrow \left(p \mid n \Rightarrow \left(\neg (\operatorname{T}\left(\operatorname{toNat}\left(\operatorname{emod}\left(r - 1, (p: \mathbb{Z})\right)\right)\right): \operatorname{ZMod}\left(p\right)) = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator_isPrimitive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling; Mikhail Kurkov (2014). *OEIS A248667: primitive numerator polynomials and Kurkov's composite-term conjecture*. URL: <https://oeis.org/A248667>.

*Commentary.*

The leading coefficient is n^(n-1), so a prime dividing all integer coefficients must divide n. Conversely a prime divisor p of n divides every coefficient precisely when reduction in ZMod p gives the zero polynomial. The preceding constant reduction identifies that test with the vanishing of T(s). Primitivity over the integers is equivalent to the absence of a prime dividing all coefficients.

**Theorem 1.4 (Closure under positive divisors).**

$$\forall n \in \mathbb{N},\; \forall d \in \mathbb{N},\; \forall r \in \mathbb{Z},\; 0 < n \Rightarrow \left(0 < d \Rightarrow \left(d \mid n \Rightarrow \left(\operatorname{IsPrimitive}\left(\operatorname{shiftedNumerator}\left(n, r\right)\right) \Rightarrow \operatorname{IsPrimitive}\left(\operatorname{shiftedNumerator}\left(d, r\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator_divisor_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling; Mikhail Kurkov (2014). *OEIS A248667: primitive numerator polynomials and Kurkov's composite-term conjecture*. URL: <https://oeis.org/A248667>.

*Commentary.*

Every prime divisor of a positive divisor d of n is also a prime divisor of n. At the fixed integer shift r the residue criterion at these primes is identical.

**Theorem 1.5 (Closure under products).**

$$\forall n \in \mathbb{N},\; \forall m \in \mathbb{N},\; \forall r \in \mathbb{Z},\; 0 < n \Rightarrow \left(0 < m \Rightarrow \left(\operatorname{IsPrimitive}\left(\operatorname{shiftedNumerator}\left(n, r\right)\right) \Rightarrow \left(\operatorname{IsPrimitive}\left(\operatorname{shiftedNumerator}\left(m, r\right)\right) \Rightarrow \operatorname{IsPrimitive}\left(\operatorname{shiftedNumerator}\left(n \cdot m, r\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator_mul_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling; Mikhail Kurkov (2014). *OEIS A248667: primitive numerator polynomials and Kurkov's composite-term conjecture*. URL: <https://oeis.org/A248667>.

*Commentary.*

A prime dividing the product of two positive indices divides at least one factor. If both factors are primitive at the same shift, their residue conditions cover every prime divisor of the product.

## References

- Truth anchor: `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator`
- Truth anchor: `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator_divisor_closed`
- Truth anchor: `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator_isPrimitive_iff`
- Truth anchor: `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator_map_eq_C`
- Truth anchor: `D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.shiftedNumerator_mul_closed`
- Dependency: [D5/S1/Recurrence/Invariants/SelfReferentialQuotientFirstOccurrence](../../../S1/Recurrence/Invariants/SelfReferentialQuotientFirstOccurrence.md)
- Dependency: [D5/S3/Arith/PolynomialValues/KurkovA248667CompositeFactorization](KurkovA248667CompositeFactorization.md)
