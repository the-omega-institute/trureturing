# Zero-free disks for the negative-index Fibonacci reciprocal sums

## Abstract

The normalized reciprocal sum and the zero-remainder factor are zero-free on their respective disks.

Under the reciprocal change of variable z = −1/x^k, the two disk exclusions supply the root estimates for Mane v5, §6, Conjecture 6.6. The positive-remainder estimate uses the open disk of radius 1/h. After removing the factor of z for remainder zero, the estimate uses the closed disk of radius 1/(h−1), with h−1 computed in the naturals. https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6

**Definition 1.1 (Active positive indices).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N},\; (\operatorname{activeTail}\left(k, h, r\right) : \operatorname{Finset}\left(\mathbb{N}\right)) = \operatorname{Finset}.\operatorname{filter}\left(((i : \mathbb{N}) \mapsto 1 \le i \land r + k \cdot i \le h - i), \operatorname{Finset}.\operatorname{range}\left(h\right)\right)$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.activeTail` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* S. R. Mane (2026). *Identically vanishing k-generalized Fibonacci polynomials*. URL: <https://arxiv.org/abs/2507.11596v4>.

*Commentary.*

The lower bound on i leaves the affine term at index zero outside the tail.

**Definition 1.2 (Scaled tail summand).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N}, i \in \mathbb{N}, z \in \mathbb{C},\; (\operatorname{scaledTerm}\left(k, h, r, i, z\right) : \mathbb{C}) = \operatorname{Complex}.\operatorname{ofReal}\left(\frac{(\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{choose}\left(h - i, r + k \cdot i\right)\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(\operatorname{Nat}.\operatorname{choose}\left(h, r\right)\right) : \mathbb{R})}\right) \cdot \frac{z^{k \cdot i} \cdot \left(z - \operatorname{Complex}.\operatorname{ofReal}\left(\frac{(\operatorname{Nat}.\operatorname{cast}\left(r + k \cdot i\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(h - i\right) : \mathbb{R})}\right)\right)}{\left(1 - z\right)^{k \cdot i + i}}$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.scaledTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The binomial ratio and the ratio of indices are formed in the reals before applying the real-to-complex embedding.

**Definition 1.3 (The affine term plus the active tail).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N}, z \in \mathbb{C},\; (\operatorname{normalized}\left(k, h, r, z\right) : \mathbb{C}) = z - \operatorname{Complex}.\operatorname{ofReal}\left(\frac{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(h\right) : \mathbb{R})}\right) + \sum_{i \in \operatorname{activeTail}\left(k, h, r\right)}\,\operatorname{scaledTerm}\left(k, h, r, i, z\right)$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.normalized` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The constant shift in the affine term is also formed in the reals.

**Theorem 1.4 (Positive remainder gives an open zero-free disk).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N}, z \in \mathbb{C},\; 3 \le k \Rightarrow \left(1 \le r \Rightarrow \left(r < h \Rightarrow \left(\left\lVert z \right\rVert < \frac{1}{(\operatorname{Nat}.\operatorname{cast}\left(h\right) : \mathbb{R})} \Rightarrow \operatorname{normalized}\left(k, h, r, z\right) \ne 0\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.normalized_ne_zero_of_norm_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the closed disk of radius 1/h, the derivative of the normalized function minus the identity has norm at most 105/118. The resulting difference estimate, conjugation symmetry and the nonpositive value at the real endpoint exclude zeros in the open disk.

**Theorem 1.5 (The zero-remainder factor is nonzero on the closed disk).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, z \in \mathbb{C}, s \in \operatorname{Finset}\left(\mathbb{N}\right),\; 3 \le k \Rightarrow \left((\forall i \in \mathbb{N},\; i \in s \Rightarrow \left(1 \le i \land k \cdot i \le h - i\right)) \Rightarrow \left(\left\lVert z \right\rVert \le \frac{1}{(\operatorname{Nat}.\operatorname{cast}\left((h - 1 : \mathbb{N})\right) : \mathbb{R})} \Rightarrow (1 : \mathbb{C}) + \sum_{i \in s}\,\operatorname{zeroRemainderTerm}\left(k, h, i, z\right) \ne 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.one_add_zero_remainder_sum_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite set can be any set of indices satisfying the displayed guard. On the closed disk the sum has norm at most 40/59, which excludes cancellation with the constant one.

## References

- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.activeTail`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.normalized`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.normalized_ne_zero_of_norm_lt`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.one_add_zero_remainder_sum_ne_zero`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.scaledTerm`
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciReciprocal](NegativeIndexFibonacciReciprocal.md)
