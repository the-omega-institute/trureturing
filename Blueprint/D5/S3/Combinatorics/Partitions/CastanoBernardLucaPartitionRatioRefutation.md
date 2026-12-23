# A counterexample to the Castaño–Bernard–Luca partition-ratio conjecture

## Abstract

Allowed parts in growing blocks force arbitrarily late increases in the partition ratio.

**Definition 1.1 (The restricted partition coefficient).**

$$\forall A \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall n \in \mathbb{N},\; \operatorname{coefficient}\left(A, n\right) = \operatorname{Finset.card}\left(\left(\operatorname{Nat.Partition.restricted}\left(n, \lambda \left(a : \mathbb{N}\right) \mapsto a \in A\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.coefficient` (`✓ std3`).

*Citation.* Carlos Castaño-Bernard and Florian Luca (2021). *On Petersson’s partition limit formula*. DOI: [10.1142/S1793042121500408](https://doi.org/10.1142/S1793042121500408). URL: <https://arxiv.org/abs/2011.14601v1>.

*Commentary.*

Nat.Partition.restricted keeps the positive multisets of sum n whose parts belong to A. Its cardinality is the coefficient of degree n in the ordinary Euler product for A. The decision instance for membership is classical.

**Definition 1.2 (The ratio at k = 0).**

$$\forall A \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall n \in \mathbb{N},\; \operatorname{ratio}\left(A, n\right) = \frac{\left(\operatorname{coefficient}\left(A, n\right) : \mathbb{Q}\right) - \begin{cases}0&n = 0\\\left(\operatorname{coefficient}\left(A, n - 1\right) : \mathbb{Q}\right)&\text{otherwise}\end{cases}}{\left(\operatorname{coefficient}\left(A, n\right) : \mathbb{Q}\right)}$$

*Formalization.* `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.ratio` (`✓ std3`).

*Citation.* Carlos Castaño-Bernard and Florian Luca (2021). *On Petersson’s partition limit formula*. DOI: [10.1142/S1793042121500408](https://doi.org/10.1142/S1793042121500408). URL: <https://arxiv.org/abs/2011.14601v1>.

*Commentary.*

Multiplication of the ordinary Euler product by 1 − X gives the numerator. The zero extension at degree −1 handles n = 0. The formula uses rational division, with the conjecture comparing ratios where both denominators are positive.

**Definition 1.3 (Eventual strict decrease under all deletion conditions).**

$$\left(\operatorname{claim} : \operatorname{Prop}\right) = \left(\forall A \in \operatorname{Set}\left(\mathbb{N}\right),\; \left(\forall a \in \mathbb{N},\; a \in A \Rightarrow 0 < a\right) \Rightarrow \left(\left(\forall j \in \mathbb{N},\; 0 < j \Rightarrow \left(\left(j : \mathbb{N}\infty\right) < \operatorname{Set.encard}\left(A\right) \land \left(\forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \operatorname{Finset.card}\left(S\right) = j \Rightarrow \left(\left(S : \operatorname{Set}\left(\mathbb{N}\right)\right) \subseteq A \Rightarrow \left(\forall d \in \mathbb{N},\; \left(\forall a \in \mathbb{N},\; a \in A \setminus \left(S : \operatorname{Set}\left(\mathbb{N}\right)\right) \Rightarrow d \mid a\right) \Rightarrow d = 1\right)\right)\right)\right)\right) \Rightarrow \left(\exists N \in \mathbb{N},\; \forall n \in \mathbb{N},\; N \le n \Rightarrow \left(0 < n \Rightarrow \left(0 < \operatorname{coefficient}\left(A, n\right) \Rightarrow \left(0 < \operatorname{coefficient}\left(A, n + 1\right) \Rightarrow \operatorname{ratio}\left(A, n + 1\right) < \operatorname{ratio}\left(A, n\right)\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.claim` (`✓ std3`).

*Citation.* Carlos Castaño-Bernard and Florian Luca (2021). *On Petersson’s partition limit formula*. DOI: [10.1142/S1793042121500408](https://doi.org/10.1142/S1793042121500408). URL: <https://arxiv.org/abs/2011.14601v1>.

*Commentary.*

At k = 0 the hypotheses require every Pⱼ for j ≥ 1. The extended cardinality of A exceeds j and every common natural divisor of the remaining parts after a j-element deletion is 1. Adjacent comparisons express the eventual strict decrease asserted in Conjecture 1.

**Theorem 1.4 (The ratios increase at arbitrarily large indices).**

$$\neg \left(\forall A \in \operatorname{Set}\left(\mathbb{N}\right),\; \left(\forall a \in \mathbb{N},\; a \in A \Rightarrow 0 < a\right) \Rightarrow \left(\left(\forall j \in \mathbb{N},\; 0 < j \Rightarrow \left(\left(j : \mathbb{N}\infty\right) < \operatorname{Set.encard}\left(A\right) \land \left(\forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \operatorname{Finset.card}\left(S\right) = j \Rightarrow \left(\left(S : \operatorname{Set}\left(\mathbb{N}\right)\right) \subseteq A \Rightarrow \left(\forall d \in \mathbb{N},\; \left(\forall a \in \mathbb{N},\; a \in A \setminus \left(S : \operatorname{Set}\left(\mathbb{N}\right)\right) \Rightarrow d \mid a\right) \Rightarrow d = 1\right)\right)\right)\right)\right) \Rightarrow \left(\exists N \in \mathbb{N},\; \forall n \in \mathbb{N},\; N \le n \Rightarrow \left(0 < n \Rightarrow \left(0 < \operatorname{coefficient}\left(A, n\right) \Rightarrow \left(0 < \operatorname{coefficient}\left(A, n + 1\right) \Rightarrow \operatorname{ratio}\left(A, n + 1\right) < \operatorname{ratio}\left(A, n\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/castano-bernard-luca-partition-ratio-conjecture` (refuted) by `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"castano-bernard-luca-partition-ratio-conjecture","declaration_gid":"D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Carlos Castaño-Bernard and Florian Luca (2021). *On Petersson’s partition limit formula*. DOI: [10.1142/S1793042121500408](https://doi.org/10.1142/S1793042121500408). URL: <https://arxiv.org/abs/2011.14601v1>.

*Commentary.*

Start from the allowed parts 1, 2 and 3. At degrees below twice a new block's least part, a partition uses at most one part from that block. Splitting off this part adds a partial sum of old coefficients. Bounds from the exact two-and-three-part count let the new second difference dominate the product of the first differences after multiplication by the center coefficient. This proves strict log-convexity at the selected triple.

Each later block starts above the previous selected triple, preserving all three coefficients. The union is infinite, and every finite deletion leaves a consecutive pair with gcd one. The part 1 makes all coefficients positive. Cross multiplication then gives strict increases of the paper's ratio above any proposed cutoff. Since the conjecture ranges over all integral k, the single specialization k = 0 refutes it.

Source for the assertion and the coefficient convention `D5/L/Analysis/castanobernardluca2021partitionratios`

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.coefficient`
- Truth anchor: `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.ratio`
- Truth anchor: `D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.result`
