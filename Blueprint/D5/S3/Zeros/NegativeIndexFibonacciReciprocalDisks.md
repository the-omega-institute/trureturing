# Zero-free disks for the negative-index Fibonacci reciprocal sums

## Abstract

The reciprocal sum and the zero-remainder factor are zero-free on their respective disks.

Under the reciprocal change of variable z = −1/x^k, the two disk exclusions supply the root estimates for Mane v5, §6, Conjecture 6.6. The positive-remainder estimate uses the open disk of radius 1/h. After removing the factor of z for remainder zero, the estimate uses the closed disk of radius 1/(h−1), with h−1 computed in the naturals. https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6

**Theorem 1.1 (Positive remainder gives an open zero-free disk).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, r \in \mathbb{N}, z \in \mathbb{C},\; 3 \le k \Rightarrow \left(1 \le r \Rightarrow \left(r < h \Rightarrow \left(\left\lVert z \right\rVert < \frac{1}{(\operatorname{Nat}.\operatorname{cast}\left(h\right) : \mathbb{R})} \Rightarrow \operatorname{reciprocalSum}\left(k, h, r, z\right) \ne 0\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.normalized_ne_zero_of_norm_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Splitting off index zero gives $\operatorname{reciprocalSum}\left(k, h, r, z\right) = z - \frac{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{C})}{(\operatorname{Nat}.\operatorname{cast}\left(h\right) : \mathbb{C})} + \sum_{i \in \operatorname{Finset}.\operatorname{erase}\left(\operatorname{activeIndices}\left(k, h, r\right), 0\right)}\,\operatorname{reciprocalTerm}\left(k, h, r, i, z\right)$.

On the closed disk of radius 1/h, the derivative of the reciprocal sum minus the identity has norm at most 105/118. The resulting difference estimate, conjugation symmetry and the nonpositive real part at the right endpoint exclude zeros in the open disk.

**Theorem 1.2 (The zero-remainder factor is nonzero on the closed disk).**

$$\forall k \in \mathbb{N}, h \in \mathbb{N}, z \in \mathbb{C}, s \in \operatorname{Finset}\left(\mathbb{N}\right),\; 3 \le k \Rightarrow \left((\forall i \in \mathbb{N},\; i \in s \Rightarrow \left(1 \le i \land k \cdot i \le h - i\right)) \Rightarrow \left(\left\lVert z \right\rVert \le \frac{1}{(\operatorname{Nat}.\operatorname{cast}\left((h - 1 : \mathbb{N})\right) : \mathbb{R})} \Rightarrow (1 : \mathbb{C}) + \sum_{i \in s}\,\operatorname{zeroRemainderTerm}\left(k, h, i, z\right) \ne 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.one_add_zero_remainder_sum_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite set can be any set of indices satisfying the displayed guard. On the closed disk the sum has norm at most 40/59, which excludes cancellation with the constant one.

## References

- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.normalized_ne_zero_of_norm_lt`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.one_add_zero_remainder_sum_ne_zero`
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciReciprocal](NegativeIndexFibonacciReciprocal.md)
