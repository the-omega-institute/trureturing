# Agama's Conjecture 4.1 is false

## Abstract

The complete-subset count violates the big-O bound in Agama's arXiv Conjecture 4.1.

**Definition 1.1 (The proposed asymptotic upper bound).**

$$claim \iff \operatorname{IsBigO}\left(atTop, \Lambda N:\mathbb{N}, \operatorname{cast}\left(\operatorname{completeCount}\left(N\right), \mathbb{R}\right), \Lambda N:\mathbb{N}, \operatorname{cast}\left(N, \mathbb{R}\right) \cdot \log (\operatorname{cast}\left(N, \mathbb{R}\right)) \cdot \log (\log (\operatorname{cast}\left(N, \mathbb{R}\right)))\right)$$

*Formalization.* `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.claim` (`✓ std3`).

*Citation.* Theophilus Agama (2020). *Complete Sets*. DOI: [10.1007/s13226-020-0433-5](https://doi.org/10.1007/s13226-020-0433-5). URL: <https://arxiv.org/abs/1802.05124v2>.

*Commentary.*

Conjecture 4.1 of arXiv v2 takes the complete-subset count of {1, …, N}. The filter atTop is on the natural numbers. The count and N are cast to the reals, and both logarithms are natural logarithms.

**Theorem 1.2 (The count exceeds the proposed scale).**

$$\neg \operatorname{IsBigO}\left(atTop, \Lambda N:\mathbb{N}, \operatorname{cast}\left(\operatorname{completeCount}\left(N\right), \mathbb{R}\right), \Lambda N:\mathbb{N}, \operatorname{cast}\left(N, \mathbb{R}\right) \cdot \log (\operatorname{cast}\left(N, \mathbb{R}\right)) \cdot \log (\log (\operatorname{cast}\left(N, \mathbb{R}\right)))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Along N = 4k the complementary-pair lower bound is a middle binomial coefficient. For k at least six, that coefficient dominates the fourth binomial coefficient, which is at least k⁴/24. At large N each logarithm is nonnegative and at most N, so the proposed scale is at most N³. For any proposed positive big-O constant c, take k beyond its eventual threshold and greater than 1536c. The lower and upper estimates then contradict each other at N = 4k.

## References

- Truth anchor: `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.claim`
- Truth anchor: `D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.result`
- Dependency: [D5/S3/Arith/AgamaCompleteSubsetCount/Families](Families.md)
