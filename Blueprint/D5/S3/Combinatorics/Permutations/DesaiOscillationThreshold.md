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

Write T(n,k) = n(n − 1)Oscillation(n,k). At k = n the exact value of T is (−1) to the power n times n/(n + 2). The two limits use this scale and take the near-full range from Remark 1.11. The range in Question 17.4 is implicit.

**Theorem 1.2 (The critical-window profile).**

$$\forall K \in \mathbb{N} \to \mathbb{N},\; \operatorname{Eventually}\left((fun n: \mathbb{N} \mapsto 2 \le K\left(n\right) \land K\left(n\right) \le n \land n \le 2\cdot K\left(n\right)), atTop\right) \implies \forall l \in \mathbb{R},\; 0 \le l \implies \operatorname{Tendsto}\left((fun n: \mathbb{N} \mapsto \frac{(n-K\left(n\right): \mathbb{R})^{2}}{(n: \mathbb{R})}), atTop, \operatorname{nhds}\left(l\right)\right) \implies \operatorname{Tendsto}\left((fun n: \mathbb{N} \mapsto (-1)^{n}\cdot(n: \mathbb{R})\cdot((n: \mathbb{R})-1)\cdot \operatorname{Oscillation}\left(n, K\left(n\right)\right)), atTop, \operatorname{nhds}\left(\operatorname{exp}\left(-2\cdot l\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.critical_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aryan Desai (2026). *Separation probabilities for products of two random cycles*. URL: <https://arxiv.org/html/2612.04448v1>.

*Commentary.*

The eventual range is 2 ≤ k(n) ≤ n and n ≤ 2k(n), and c(n) = n − k(n). A finite limit λ ≥ 0 of c(n)²/n gives the limit exp(−2λ) for (−1) to the power n times T(n,k(n)). In particular the limit is 1 when c(n) is of smaller order than the square root of n.

A uniform estimate replaces the random weight by its value at the integer part of k²/n. The variance controls typical overlaps and an exponential probability bound controls small overlaps. When c/n tends to zero the reference weight tends to one. The signed kernel then converges by domination of the binomial-moment series for the complementary overlap.

**Theorem 1.3 (Decay above the critical window).**

$$\forall K \in \mathbb{N} \to \mathbb{N},\; \operatorname{Eventually}\left((fun n: \mathbb{N} \mapsto 2 \le K\left(n\right) \land K\left(n\right) \le n \land n \le 2\cdot K\left(n\right)), atTop\right) \implies \operatorname{Tendsto}\left((fun n: \mathbb{N} \mapsto \frac{(n-K\left(n\right): \mathbb{R})^{2}}{(n: \mathbb{R})}), atTop, atTop\right) \implies \operatorname{Tendsto}\left((fun n: \mathbb{N} \mapsto (n: \mathbb{R})\cdot((n: \mathbb{R})-1)\cdot \operatorname{Oscillation}\left(n, K\left(n\right)\right)), atTop, \operatorname{nhds}\left(0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.supercritical_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aryan Desai (2026). *Separation probabilities for products of two random cycles*. URL: <https://arxiv.org/html/2612.04448v1>.

*Commentary.*

In the same eventual range, c(n)²/n tending to positive infinity gives T(n,k(n)) tending to zero. This includes the midpoint n = 2k. Pair each element of a fixed complement with a distinct element outside it. Swapping the first split pair reverses overlap parity. The split count's second moment bounds the remaining mass, and the reference weight stays bounded.

The unrestricted decay assertion for all 2 ≤ k ≤ n is a separate result. Along n = j³ and k = j, the scaled oscillation tends to 5/24 while the original overlap parity kernel tends to 1. A separate Lean development checks this subsequence. The stronger sparse example with kernel tending to zero and scaled oscillation diverging has a written derivation.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.critical_limit`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.oscillation`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.supercritical_limit`
- Dependency: [D5/S3/Combinatorics/Permutations/DesaiFiniteOverlap](DesaiFiniteOverlap.md)
