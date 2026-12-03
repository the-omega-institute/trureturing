# Refutation of the proposed inequality

## Abstract

Wang–Hou Problem 5.4 in native uniform multiset semantics.

**Definition 1.1 (Proposed universal product bound).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.claim` (`✓ std3`).

*Citation.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

For every positive n and 1 <= t <= k, take any two finite families of multisets on Fin n, each member of total multiplicity k. If every cross pair has multiset intersection cardinality at least t, the product of the family cardinalities is at most choose(n+k-t-1,k-t)^2. Coincident and empty families are permitted.

**Theorem 1.2 (Refutation using the classic core family).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hongkui Wang, Xinmin Hou (2024). *The maximal sum of sizes of cross intersecting families for multisets*. DOI: [10.48550/arXiv.2411.02960](https://doi.org/10.48550/arXiv.2411.02960). URL: <https://arxiv.org/abs/2411.02960v1>.

*Commentary.*

This is the negation of claim. The proof uses the Meagher–Purdy G(1) family for k=t+2: a core of t+2 distinct labels, the full core, and every multiset obtained by deleting one core label and adding one copy of a different label. Its size is 1+(t+2)(n-1), and any cross pair shares at least t distinct core labels. When t+2 <= n < 2t+2 it exceeds the star-square bound. For n=7, k=5, t=3 the product is 961 and the proposed upper bound is 784. The earlier construction receives explicit credit. The general maximum remains open here.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.result`
