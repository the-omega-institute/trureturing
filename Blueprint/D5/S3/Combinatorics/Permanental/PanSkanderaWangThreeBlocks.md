# Pan–Skandera–Wang’s three-block inequality

## Abstract

The three closed intervals at two shared cuts dominate the three residue classes in a unit interval order.

Number the elements of a unit interval order in the source’s canonical labeling. In row i, the antiadjacency matrix A equals one through column bᵢ and zero afterwards. The endpoints bᵢ are nondecreasing and satisfy i ≤ bᵢ ≤ n. Write p(S) for the real permanent of A on the principal index set S. The empty principal permanent is one.

**Theorem 1.1 (Factors of any principal permanent).**

$$\operatorname{p}\left(S\right) = \prod_{i \in S} \operatorname{c}\left(i, S\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks.principalPermanent_eq_rowFactor_prod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sihong Pan, Mark Skandera, Jiayuan Wang (2026). *Permanental Inequalities, Unit Interval Orders, and Bruhat-Increasing Maps*. DOI: [10.48550/arXiv.2610.04809](https://doi.org/10.48550/arXiv.2610.04809). URL: <https://arxiv.org/abs/2610.04809v2>.

*Commentary.*

For every principal index set S, c(i,S) counts the columns j in S with i ≤ j ≤ bᵢ. In row order, every column chosen by an earlier row is present in the current row’s allowed prefix. Subtracting the number of earlier rows gives exactly c(i,S) choices independent of the earlier selections. The factors are natural counts cast to the reals.

**Theorem 1.2 (Conjecture 10.1).**

$$\operatorname{p}\left(R_{0}\right) \cdot \operatorname{p}\left(R_{1}\right) \cdot \operatorname{p}\left(R_{2}\right) \le \operatorname{p}\left(\operatorname{I}\left(1, h_{1}\right)\right) \cdot \operatorname{p}\left(\operatorname{I}\left(h_{1}, h_{2}\right)\right) \cdot \operatorname{p}\left(\operatorname{I}\left(h_{2}, n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks.conjecture_10_1` (`✓ std3`). ∎

*Resolves.* `Problems/psw-three-block-permanental-inequality` (proved) by `D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks.conjecture_10_1`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"psw-three-block-permanental-inequality","declaration_gid":"D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks.conjecture_10_1","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sihong Pan, Mark Skandera, Jiayuan Wang (2026). *Permanental Inequalities, Unit Interval Orders, and Bruhat-Increasing Maps*. DOI: [10.48550/arXiv.2610.04809](https://doi.org/10.48550/arXiv.2610.04809). URL: <https://arxiv.org/abs/2610.04809v2>.

*Commentary.*

For every pair 1 ≤ h₁ < h₂ ≤ n, let Rᵣ consist of the one-based indices congruent to r modulo three. Write I(a,b) for the closed interval [a,b] inside [1,n]. Thus h₁ belongs to the first and second intervals, and h₂ belongs to the second and third. Lean tests membership using i.val + 1.

First use the disjoint blocks [1,h₁], [h₁+1,h₂], and [h₂+1,n]. A residue factor reaches w+1 if row i reaches column i+3w. If j is the last such row, its prefix and monotonicity give 2w further rows that reach distance w. Each cut can eliminate at most w rows from the distance-w count. With no qualifying residue row the count comparison is immediate. Sorting the two lists of factors turns the threshold comparisons into the product comparison.

Extend each allowed permutation of the second or third block by fixing the added left endpoint. Its diagonal entry is one. This also works at h₂ = n, where the last disjoint block is empty. At n = 2 the zero residue class is empty.

## References

- Truth anchor: `D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks.conjecture_10_1`
- Truth anchor: `D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks.principalPermanent_eq_rowFactor_prod`
- Dependency: [D5/S3/Combinatorics/Permanental/PanSkanderaWangAllSplitsChain](PanSkanderaWangAllSplitsChain.md)
