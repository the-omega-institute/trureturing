# Complete subsets from complementary pairs

## Abstract

Complementary pairs give a middle-binomial lower bound for complete subsets of a positive interval.

**Definition 1.1 (Completeness over the integers).**

$$\forall A:\operatorname{Finset}\left(\mathbb{Z}\right), \operatorname{Complete}\left(A\right) \iff \sum_{a \in A} a \mid \prod_{a \in A} a$$

*Formalization.* `D5/S3/Arith/AgamaCompleteSubsetCount/Families.Complete` (`✓ std3`).

*Citation.* Theophilus Agama (2020). *Complete Sets*. DOI: [10.1007/s13226-020-0433-5](https://doi.org/10.1007/s13226-020-0433-5). URL: <https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf>.

*Commentary.*

Agama's Definition 3.1 (journal p. 818 and arXiv v2 p. 2) requires the product of the elements to be an integer multiple of their sum. The empty set contributes zero to the count, since zero does not divide one.

**Definition 1.2 (Counting complete subsets of the positive interval).**

$$\forall N:\mathbb{N}, \operatorname{completeCount}\left(N\right) = \lvert \{ A \subseteq [1, \operatorname{cast}\left(N, \mathbb{Z}\right)]_{\mathbb{Z}} \mid \operatorname{Complete}\left(A\right) \} \rvert$$

*Formalization.* `D5/S3/Arith/AgamaCompleteSubsetCount/Families.completeCount` (`✓ std3`).

*Citation.* Theophilus Agama (2020). *Complete Sets*. DOI: [10.1007/s13226-020-0433-5](https://doi.org/10.1007/s13226-020-0433-5). URL: <https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf>.

*Commentary.*

The powerset contains every finite subset of the inclusive integer interval from 1 to N. Take the cardinality after filtering by completeness.

**Theorem 1.3 (A middle-binomial lower bound).**

$$\forall k:\mathbb{N}, 1 \le k \Rightarrow \operatorname{choose}\left(2 k-3, k-2\right) \le \operatorname{completeCount}\left(4 k-1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/AgamaCompleteSubsetCount/Families.choose_le_completeCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k at least three, use the pair {a, 4k−a} for each lower endpoint a from 1 to 2k−1. The pairs are disjoint, and their upper endpoints run from 2k+1 to 4k−1. Choose k lower endpoints, with 2 and k forced. The chosen pairs sum to 4k². Their forced pair products are 4(2k−1) and 3k², so their product is divisible by 4k². Intersecting the union with the lower-endpoint interval recovers the chosen endpoints. Removing 2 and k recovers the free choice of k−2 out of 2k−3 endpoints.

The formula uses natural-number subtraction. At k = 1 and k = 2 the binomial coefficient is one and the complete singleton {1} supplies the bound. At k = 0 the coefficient is one and the interval has no complete subsets.

## References

- Truth anchor: `D5/S3/Arith/AgamaCompleteSubsetCount/Families.Complete`
- Truth anchor: `D5/S3/Arith/AgamaCompleteSubsetCount/Families.choose_le_completeCount`
- Truth anchor: `D5/S3/Arith/AgamaCompleteSubsetCount/Families.completeCount`
