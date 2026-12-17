# Negative-index Fibonacci reciprocal root equations

## Abstract

Finite reciprocal sums give exact root equations for the negative-index generalized Fibonacci polynomials.

For the backward recurrence, a k m is the integer polynomial at source index 1−m. Writing m = hk+r with r < k groups the binomial expansion by the quotient h and remainder r. The active indices retain the binomial terms that can contribute. These equations supply the reciprocal change of variable for the upper-bound clause of Mane v5, §6, Conjecture 6.6. https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6

**Definition 1.1 (Active binomial indices).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N},\; (\operatorname{activeIndices}\left(k, h, r\right) : \operatorname{Finset}\left(\mathbb{N}\right)) = \operatorname{Finset}.\operatorname{filter}\left(((i : \mathbb{N}) \mapsto r + k \cdot i \le h - i), \operatorname{Finset}.\operatorname{range}\left(h\right)\right)$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.activeIndices` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* S. R. Mane (2026). *Identically vanishing k-generalized Fibonacci polynomials*. URL: <https://arxiv.org/abs/2507.11596v4>.

*Commentary.*

The filter bounds the lower binomial index by the upper index. Subtraction in the natural-number indices and exponents is truncated.

**Definition 1.2 (Reciprocal summand).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N}, i \in \mathbb{N}, z \in \mathbb{C},\; (\operatorname{reciprocalTerm}\left(k, h, r, i, z\right) : \mathbb{C}) = \frac{(\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{choose}\left(h - i, r + k \cdot i\right)\right) : \mathbb{C})}{(\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{choose}\left(h, r\right)\right) : \mathbb{C})} \cdot \frac{z^{k \cdot i} \cdot \left(z - \frac{(\operatorname{Nat}.\operatorname{cast}\left(r + k \cdot i\right) : \mathbb{C})}{(\operatorname{Nat}.\operatorname{cast}\left(h - i\right) : \mathbb{C})}\right)}{\left(1 - z\right)^{k \cdot i + i}}$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.reciprocalTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The binomial coefficients are computed in the naturals and then cast to the complex numbers before forming the ratio.

**Definition 1.3 (Sum over all active indices).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N}, z \in \mathbb{C},\; (\operatorname{reciprocalSum}\left(k, h, r, z\right) : \mathbb{C}) = \sum_{i \in \operatorname{activeIndices}\left(k, h, r\right)}\,\operatorname{reciprocalTerm}\left(k, h, r, i, z\right)$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.reciprocalSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The index-zero term belongs to this sum whenever h is positive and r ≤ h.

**Theorem 1.4 (Root equation in the reciprocal variable).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N}, x \in \mathbb{C},\; 2 \le k \Rightarrow \left(r < k \Rightarrow \left(r < h \Rightarrow \left(x \ne 0 \Rightarrow \left(x^{k} \ne -1 \Rightarrow \left(\operatorname{Polynomial}.\operatorname{eval}\left(x, \operatorname{Polynomial}.\operatorname{map}\left(\operatorname{Int}.\operatorname{castRingHom}\left(\mathbb{C}\right), \operatorname{a}\left(k, h \cdot k + r\right)\right)\right) = 0 \Leftrightarrow \operatorname{reciprocalSum}\left(k, h, r, \frac{(-1 : \mathbb{C})}{x^{k}}\right) = 0\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.eval_map_eq_zero_iff_reciprocalSum_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The guards on x make the change of variable and the cancellation of the normalization factors valid.

**Theorem 1.5 (The index-zero term and the remaining sum).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N}, z \in \mathbb{C},\; 0 < h \Rightarrow \left(r \le h \Rightarrow \operatorname{reciprocalSum}\left(k, h, r, z\right) = z - \frac{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{C})}{(\operatorname{Nat}.\operatorname{cast}\left(h\right) : \mathbb{C})} + \sum_{i \in \operatorname{Finset}.\operatorname{erase}\left(\operatorname{activeIndices}\left(k, h, r\right), 0\right)}\,\operatorname{reciprocalTerm}\left(k, h, r, i, z\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.reciprocalSum_eq_affine_add_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At index zero the two binomial coefficients coincide and the denominator power has exponent zero.

**Definition 1.6 (Zero-remainder summand after extracting a factor of z).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, i \in \mathbb{N}, z \in \mathbb{C},\; (\operatorname{zeroRemainderTerm}\left(k, h, i, z\right) : \mathbb{C}) = (\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{choose}\left(h - i, k \cdot i\right)\right) : \mathbb{C}) \cdot \frac{z^{k \cdot i - 1} \cdot \left(z - \frac{(\operatorname{Nat}.\operatorname{cast}\left(k \cdot i\right) : \mathbb{C})}{(\operatorname{Nat}.\operatorname{cast}\left(h - i\right) : \mathbb{C})}\right)}{\left(1 - z\right)^{k \cdot i + i}}$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.zeroRemainderTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With remainder zero the normalizing binomial coefficient is one, and removing one factor of z decreases the numerator exponent by one.

**Theorem 1.7 (Root equation for remainder zero).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, x \in \mathbb{C},\; 2 \le k \Rightarrow \left(0 < h \Rightarrow \left(x \ne 0 \Rightarrow \left(x^{k} \ne -1 \Rightarrow \left(\operatorname{Polynomial}.\operatorname{eval}\left(x, \operatorname{Polynomial}.\operatorname{map}\left(\operatorname{Int}.\operatorname{castRingHom}\left(\mathbb{C}\right), \operatorname{a}\left(k, h \cdot k\right)\right)\right) = 0 \Leftrightarrow 1 + \sum_{i \in \operatorname{Finset}.\operatorname{erase}\left(\operatorname{activeIndices}\left(k, h, 0\right), 0\right)}\,\operatorname{zeroRemainderTerm}\left(k, h, i, \frac{(-1 : \mathbb{C})}{x^{k}}\right) = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.eval_map_eq_zero_iff_zeroRemainder_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index-zero term is z and every other active term has a factor of z. The reciprocal point of a nonzero x is nonzero, so the remaining factor gives the root equation.

**Theorem 1.8 (The polynomial below the diagonal).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N},\; 2 \le k \Rightarrow \left(r < k \Rightarrow \left(h < r \Rightarrow \operatorname{a}\left(k, h \cdot k + r\right) = 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.a_eq_zero_of_quotient_lt_remainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lower binomial index exceeds the upper index in both coefficient sums.

**Theorem 1.9 (The monomial on the diagonal).**

$$\forall k \in \mathbb{N}, r \in \mathbb{N},\; 2 \le k \Rightarrow \left(r < k \Rightarrow \operatorname{a}\left(k, r \cdot k + r\right) = \left(-(\operatorname{Polynomial}.\operatorname{X} : \operatorname{Polynomial}\left(\mathbb{Z}\right))\right)^{r}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.a_eq_neg_X_pow_on_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only the index-zero term of the first coefficient sum contributes.

## References

- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.a_eq_neg_X_pow_on_diagonal`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.a_eq_zero_of_quotient_lt_remainder`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.activeIndices`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.eval_map_eq_zero_iff_reciprocalSum_eq_zero`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.eval_map_eq_zero_iff_zeroRemainder_eq_zero`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.reciprocalSum`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.reciprocalSum_eq_affine_add_tail`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.reciprocalTerm`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocal.zeroRemainderTerm`
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciFactorization](NegativeIndexFibonacciFactorization.md)
- Dependency: [D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation](NegativeIndexTribonacciAttainmentRefutation.md)
