# The near-full two-cycle oscillation threshold

## Abstract

The critical limit and supercritical decay of the scaled two-cycle oscillation in the near-full range.

**Definition 1.1 (The oscillation in Proposition 17.2).**

Lean statement: `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.oscillation`

*Formalization.* `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.oscillation` (`✓ std3`).

*Citation.* Aryan Desai (2026). *Separation probabilities for products of two random cycles*. URL: <https://arxiv.org/html/2612.04448v1>.

*Commentary.*

For n ≥ 2 and 2 ≤ k ≤ n, let M be the intersection size of two independent uniform size-k subsets of an n-element set. Its mass at m is the product of the binomial coefficients choosing m from k and k − m from n − k, divided by the binomial coefficient choosing k from n.

The oscillation is the weighted mean of (−1) to the power M divided by n(n − 1). The weight is zero at m = 0 and m = 1. For m ≥ 2 it is C(k,m)/((m − 1)(m + 2)), with C the coefficient of P in Proposition 17.2 and a = k − m. The proposition subtracts this oscillation from the smooth term.

Write T(n,k) = n(n − 1)Oscillation(n,k). At k = n the exact value of T is (−1) to the power n times n/(n + 2). Question 17.4 leaves its range implicit. Both limits imply the near-full statements registered in #40604 for the scale of Remark 1.11.

**Theorem 1.2 (The critical-window profile).**

$$\forall K \in \mathbb{N} \to \mathbb{N},\; \operatorname{Eventually}\left((fun n: \mathbb{N} \mapsto K\left(n\right) \le n), atTop\right) \implies \forall l \in \mathbb{R},\; \operatorname{Tendsto}\left((fun n: \mathbb{N} \mapsto \frac{((n-K\left(n\right): \mathbb{N}): \mathbb{R})^{2}}{(n: \mathbb{R})}), atTop, \operatorname{nhds}\left(l\right)\right) \implies \operatorname{Tendsto}\left((fun n: \mathbb{N} \mapsto (-1)^{n}\cdot(n: \mathbb{R})\cdot((n: \mathbb{R})-1)\cdot \operatorname{Oscillation}\left(n, K\left(n\right)\right)), atTop, \operatorname{nhds}\left(\operatorname{exp}\left(-2\cdot l\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.critical_limit` (`✓ std3`). ∎

*Resolves.* `Problems/desai-q17-4-near-full-oscillation` (proved) by `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.critical_limit` and `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.supercritical_limit`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"desai-q17-4-near-full-oscillation","declaration_gid":"D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.critical_limit","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"desai-q17-4-near-full-oscillation","declaration_gid":"D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.supercritical_limit","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Aryan Desai (2026). *Separation probabilities for products of two random cycles*. URL: <https://arxiv.org/html/2612.04448v1>.

*Commentary.*

Assume eventually k(n) ≤ n and let c(n) be the natural-number deficit n − k(n). If c(n)²/n has a finite real limit λ, then (−1) to the power n times T(n,k(n)) tends to exp(−2λ). The scale is nonnegative, so its finite limit is nonnegative. Finiteness also gives c(n)/n → 0, which forces 2 ≤ k(n) and n ≤ 2k(n) eventually. The signed limit is 1 when c(n) is of smaller order than the square root of n.

The support bound keeps the two uniform size-k(n) samples defined. For k(n) = n + 1, the natural deficit is zero and the Lean overlap sum is zero because the binomial denominator vanishes.

A uniform estimate replaces the random weight by its value at the integer part of k²/n. The variance controls typical overlaps and an exponential probability bound controls small overlaps. When c/n tends to zero the reference weight tends to one. The signed kernel then converges by domination of the binomial-moment series for the complementary overlap.

**Theorem 1.3 (Decay above the critical window).**

$$\forall K \in \mathbb{N} \to \mathbb{N},\; \operatorname{Eventually}\left((fun n: \mathbb{N} \mapsto n \le 2\cdot K\left(n\right)), atTop\right) \implies \operatorname{Tendsto}\left((fun n: \mathbb{N} \mapsto \frac{((n-K\left(n\right): \mathbb{N}): \mathbb{R})^{2}}{(n: \mathbb{R})}), atTop, atTop\right) \implies \operatorname{Tendsto}\left((fun n: \mathbb{N} \mapsto (n: \mathbb{R})\cdot((n: \mathbb{R})-1)\cdot \operatorname{Oscillation}\left(n, K\left(n\right)\right)), atTop, \operatorname{nhds}\left(0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.supercritical_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aryan Desai (2026). *Separation probabilities for products of two random cycles*. URL: <https://arxiv.org/html/2612.04448v1>.

*Commentary.*

Assume eventually n ≤ 2k(n). If c(n)²/n tends to positive infinity, then T(n,k(n)) tends to zero. Divergence makes the natural deficit eventually positive and hence k(n) < n. The midpoint bound gives 2 ≤ k(n) eventually and includes n = 2k. Pair each element of a fixed complement with a distinct element outside it. Swapping the first split pair reverses overlap parity. The split count's second moment bounds the remaining mass, and the reference weight stays bounded.

A separate Lean development checks the cubic subsequence n = j³ and k = j, where the deficit scale diverges, the scaled oscillation tends to 5/24, and the parity kernel tends to 1. This refutes dropping the near-full restriction from the deficit-based decay criterion. The sparse example with parity kernel tending to zero and scaled oscillation diverging has a written derivation.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.critical_limit`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.oscillation`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.supercritical_limit`
- Dependency: [D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap](DesaiFiniteOverlap.md)
