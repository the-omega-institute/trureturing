# Strict negative-index Fibonacci root amplitude

## Abstract

For k ≥ 3, 1 ≤ r < k and q > k+r+1, the negative-index root amplitude is strictly below q/r.

**Theorem 1.1 (Mane's Conjecture 8.8).**

$$\forall k \in \mathbb{N},\; \forall q \in \mathbb{N},\; \forall r \in \mathbb{N},\; \left(3 \le k \land \left(1 \le r \land \left(r < k \land k + r + 1 < q\right)\right)\right) \Rightarrow \operatorname{amplitude}\left(k, \operatorname{F}\left(k, 1 - (\operatorname{Nat}.\operatorname{cast}\left(q\right) : \mathbb{Z}) \cdot (\operatorname{Nat}.\operatorname{cast}\left(k\right) : \mathbb{Z}) - (\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{Z})\right)\right) < \frac{(\operatorname{Nat}.\operatorname{cast}\left(q\right) : \mathbb{R})}{(\operatorname{Nat}.\operatorname{cast}\left(r\right) : \mathbb{R})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/NegativeIndexFibonacciStrictAmplitude.conjecture_8_8` (`✓ std3`). ∎

*Resolves.* `Problems/mane-2026-negative-index-fibonacci-strict-amplitude` (proved) by `D5/S3/Zeros/NegativeIndexFibonacciStrictAmplitude.conjecture_8_8`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mane-2026-negative-index-fibonacci-strict-amplitude","declaration_gid":"D5/S3/Zeros/NegativeIndexFibonacciStrictAmplitude.conjecture_8_8","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* S. R. Mane (2026). *Identically vanishing k-generalized Fibonacci polynomials*. URL: <https://arxiv.org/abs/2507.11596v4>.

*Commentary.*

Mane v5, §8.5, Conjecture 8.8 opens with “The following remains an open question.” Equation (8.13) reads “ζ_{n,k} < q/r (q > k+r+1).” The printed strict guard is k+r+1 < q in Lean. The source decomposition 1−n = qk+r gives the integer index n = 1−qk−r, which is negative under the hypotheses. The bound q/r is a real quotient. https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8

The reciprocal root equation sends a nonzero root x with x^k ≠ −1 to z = −1/x^k. Set R = r/q and write z = Ru. The index-zero term becomes u−1 after dividing by R. Each positive active term has the form (Aᵢ(u−1)−Bᵢ)gᵢ(u), where Aᵢ is the rescaled binomial ratio. Take one divided difference of gᵢ at 1, writing gᵢ(u) = 1+(u−1)hᵢ(u). Finite geometric sums give hᵢ on the entire closed unit disk, including u = 1. On that disk |gᵢ(u)| ≤ 1 and |hᵢ(u)| is bounded by Mᵢ = ki+(ki+i)R/(1−R).

The resulting equation at a zero is (u−1)G(u) = ΣᵢBᵢ, with G(u) = 1+Σᵢ(Aᵢgᵢ(u)−Bᵢhᵢ(u)). On |u| ≤ 1, the coefficient bound Σᵢ(Aᵢ+BᵢMᵢ) ≤ 77/95 gives |G(u)−1| < 1, so G has positive real part. Every active Bᵢ is positive, and r+k ≤ q−1 puts i = 1 in the active sum. Their sum is therefore strictly positive. At a zero the real part of u−1 would be positive, since the inverse of G has positive real part. This contradicts |u| ≤ 1 and excludes zeros on the closed reciprocal disk |z| ≤ r/q.

Since |z| = 1/‖x‖^k, the closed-disk exclusion gives the strict bound ‖x‖^k < q/r. A root with x^k = −1 has amplitude one, which is also strictly below q/r. For a nonzero polynomial with nonzero roots, the amplitude set is finite and the supremum is one of its values, so the strict bound survives taking the supremum. The amplitude is zero for the zero polynomial or an empty nonzero-root set, and q/r is positive.

## References

- Truth anchor: `D5/S3/Zeros/NegativeIndexFibonacciStrictAmplitude.conjecture_8_8`
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound](NegativeIndexFibonacciAmplitudeBound.md)
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciReciprocal](NegativeIndexFibonacciReciprocal.md)
- Dependency: [D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients](NegativeIndexFibonacciStrictCoefficients.md)
- Dependency: [D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation](NegativeIndexTribonacciAttainmentRefutation.md)
