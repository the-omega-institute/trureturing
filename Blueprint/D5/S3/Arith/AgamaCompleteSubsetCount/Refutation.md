# Agama's Conjecture 4.1 is false

## Abstract

The complete-subset count violates the big-O bound in Agama's Conjecture 4.1.

**Definition 1.1 (The proposed asymptotic upper bound).**

$$claim \iff \operatorname{IsBigO}\left(atTop, \Lambda N:\mathbb{N}, \operatorname{cast}\left(\operatorname{completeCount}\left(N\right), \mathbb{R}\right), \Lambda N:\mathbb{N}, \operatorname{cast}\left(N, \mathbb{R}\right) \cdot \log (\operatorname{cast}\left(N, \mathbb{R}\right)) \cdot \log (\log (\operatorname{cast}\left(N, \mathbb{R}\right)))\right)$$

*Formalization.* `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.claim` (`✓ std3`).

*Citation.* Theophilus Agama (2020). *Complete Sets*. DOI: [10.1007/s13226-020-0433-5](https://doi.org/10.1007/s13226-020-0433-5). URL: <https://arxiv.org/abs/1802.05124v2>.

*Commentary.*

Conjecture 4.1 (journal p. 823 and arXiv v2 p. 6) takes the count of all complete subsets of {1, …, N}. The filter atTop is on the natural numbers. The count and N are cast to the reals, and both logarithms are natural logarithms.

**Theorem 1.2 (The count exceeds the proposed scale).**

$$\neg \operatorname{IsBigO}\left(atTop, \Lambda N:\mathbb{N}, \operatorname{cast}\left(\operatorname{completeCount}\left(N\right), \mathbb{R}\right), \Lambda N:\mathbb{N}, \operatorname{cast}\left(N, \mathbb{R}\right) \cdot \log (\operatorname{cast}\left(N, \mathbb{R}\right)) \cdot \log (\log (\operatorname{cast}\left(N, \mathbb{R}\right)))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/agama-2020-complete-sets-conjecture-4-1-refutation` (refuted) by `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"agama-2020-complete-sets-conjecture-4-1-refutation","declaration_gid":"D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

Along N = 4k the complementary-pair lower bound is a middle binomial coefficient. For k at least six, it dominates the fourth binomial coefficient, which is at least k⁴/24. At large N each logarithm is nonnegative and at most N, so the proposed scale is at most N³. Given a positive big-O constant c, take k beyond its eventual threshold and greater than 1536c. The lower and upper estimates contradict each other at N = 4k.

The classical asymptotic for the number q(m) of partitions into distinct parts (NIST DLMF 26.10.16) also implies that Agama's bound fails. For a distinct partition B of m with at least two parts, double the parts and adjoin 2m. The resulting subset of {1, …, 2m} sums to 4m, and its product is (4m) times 2 raised to |B|−1 times the product of the parts. Removing the unique maximum 2m and halving recovers B, giving C(2m) ≥ q(m)−1. GPT Pro proposed the complementary-pair construction. Historical priority for the complementary-pair bound remains unresolved.

## References

- Truth anchor: `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.claim`
- Truth anchor: `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.result`
- Dependency: [D5/S3/Arith/AgamaCompleteSubsetCount/Families](Families.md)
