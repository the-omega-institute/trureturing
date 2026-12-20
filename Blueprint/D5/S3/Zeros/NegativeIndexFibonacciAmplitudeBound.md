# Negative-index generalized Fibonacci root amplitudes

## Abstract

Mane's upper bound for negative-index root amplitudes is the floor of the absolute index divided by k.

**Definition 1.1 (Nonzero-root amplitude).**

$$\forall k \in \mathbb{N},\; \forall p \in \operatorname{Polynomial}\left(\mathbb{Z}\right),\; \operatorname{amplitude}\left(k, p\right) = \operatorname{if} p=0 \operatorname{then} 0 \operatorname{else} \operatorname{zeta}\left(k, p\right)$$

*Formalization.* `D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.amplitude` (`✓ std3`).

*Citation.* S. R. Mane (2026). *Identically vanishing k-generalized Fibonacci polynomials*. URL: <https://arxiv.org/abs/2507.11596v4>.

*Commentary.*

Mane, arXiv:2507.11596v5, §6, defines ζ for k ≥ 2 as the maximum of ‖x‖^k over nonzero complex roots, with value zero for the zero polynomial and for polynomials with no nonzero roots. The zero polynomial is assigned zero explicitly. For a nonzero integer polynomial p, zeta k p takes the real supremum of ‖x‖^k over nonzero roots after mapping the coefficients from ℤ to ℂ. The root set is finite, so a nonempty amplitude set has a maximum. The real supremum of the empty set is zero.

**Theorem 1.2 (Conjecture 6.6 upper bound).**

$$\forall k \in \mathbb{N},\; \forall n \in \mathbb{Z},\; \left(3 \le k \land n < 0\right) \Rightarrow \operatorname{amplitude}\left(k, \operatorname{F}\left(k, n\right)\right) \le (\operatorname{Nat}.\operatorname{cast}\left((\operatorname{Int}.\operatorname{natAbs}\left(n\right)/k : \mathbb{N})\right) : \mathbb{R})$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.conjecture_6_6_upper_bound` (`✓ std3`). ∎

*Resolves.* `Problems/mane-2026-negative-index-fibonacci-upper-bound` (proved) by `D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.conjecture_6_6_upper_bound`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mane-2026-negative-index-fibonacci-upper-bound","declaration_gid":"D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.conjecture_6_6_upper_bound","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* S. R. Mane (2026). *Identically vanishing k-generalized Fibonacci polynomials*. URL: <https://arxiv.org/abs/2507.11596v4>.

*Commentary.*

Mane v5, §6, Conjecture 6.6 gives the upper bound ζ ≤ ⌊|n|/k⌋ for every natural k ≥ 3 and integer n < 0. Here F k n is the integer polynomial a k (1−n).toNat from the backward recurrence. The quotient of Int.natAbs n by k is taken in ℕ before it is cast to ℝ, giving the source floor exactly. Writing 1−n = hk+r with 0 ≤ r < k, the floor is h for r > 0 and h−1 for r = 0.

The recurrence expansion gives the zero polynomial for h < r, a monomial for h = r, and the constant one at (h,r) = (1,0). The remaining cases have positive floor. Roots with x^k = −1 have amplitude one. For the other nonzero roots, the coefficient expansion transfers the root equation to a normalized sum f at z = −1/x^k.

For 1 ≤ r < h the derivative of f minus the identity has norm at most 105/118 on |z| ≤ 1/h. This makes f injective there. Conjugation forces any zero to be real, and the derivative estimate together with f(1/h) ≤ 0 rules out a zero in |z| < 1/h. For r = 0 the sum factors as z(1+E(z)), with |E(z)| ≤ 40/59 on |z| ≤ 1/(h−1). The factor 1+E(z) has no zero on that disk. Since |z| = 1/‖x‖^k, these estimates give the pointwise bound. Taking the supremum gives the upper-bound clause, including the zero and empty amplitude cases.

## References

- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.amplitude`
- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.conjecture_6_6_upper_bound`
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciFactorization](NegativeIndexFibonacciFactorization.md)
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciReciprocal](NegativeIndexFibonacciReciprocal.md)
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks](NegativeIndexFibonacciReciprocalDisks.md)
- Dependency: [D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation](NegativeIndexTribonacciAttainmentRefutation.md)
