# Prime-selected digits and cylinders

## Abstract

Prime-selected digits and cylinders

**Definition 1.1 (Reference scale).**

$$\forall n\in \mathbb{N}, (3\le n\implies A(n)= n(\log \log n)^2)\land (n< 3\implies A(n)= 1)$$

*Formalization.* `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits.lawScale` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The argument n is a natural number. The logarithms and the product are evaluated in the reals.

**Theorem 1.2 (Positive reference scale).**

$$\forall n\in \mathbb{N}, 0< A(n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits.lawScale_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound log n > 1 for n at least 3 makes the squared logarithm strictly positive.

**Theorem 1.3 (Cylinder membership).**

$$\forall w, (\forall a\in w, 0< a)\implies \forall x\in \mathbb{R}, (x\in \operatorname{Cylinder}\left(w\right)\iff \operatorname{Matches}\left(w, x\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits.mem_cylinder_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cylinder(w) is the image of (0, 1) under the word of inverse branches. Matches(w, x) checks the raw digits and requires every intermediate point, including the final tail, to lie in (0, 1).

**Theorem 1.4 (The irrational restriction).**

$$\mu= \operatorname{Restrict}\left(Volume, \{x| 0< x< 1\land \operatorname{Irrational}\left(x\right)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits.unitLebesgue_eq_irrational_restriction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here μ is real Lebesgue measure restricted to the open unit interval. The rational points removed by the second restriction have measure zero.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits.lawScale`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits.lawScale_pos`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits.mem_cylinder_iff`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits.unitLebesgue_eq_irrational_restriction`
