# A fifteen-element counterexample to Aryabhata's bound

## Abstract

A fifteen-element counterexample to Aryabhata's bound.

**Definition 1.1 (Banakh and Ravsky's Problem 6).**

$$\forall (D:\operatorname{Finset}\left(\mathbb{Z}\right)), \operatorname{Decomposable}\left(D\right)\implies \left\lVert D \right\rVert=15 \implies \operatorname{z}\left(D\right)\leq 7$$

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.claim` (`✓ std3`).

*Citation.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Problem 6 asks whether the least size of a nonempty zero-sum subset is at most seven for every decomposable integer set of size fifteen.

**Theorem 1.2 (Refutation of Problem 6).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.result` (`✓ std3`). ∎

*Resolves.* `Problems/banakh-ravsky-2019-problem-6` (refuted) by `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"banakh-ravsky-2019-problem-6","declaration_gid":"D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Take the integer construction at k = 8. All fifteen elements decompose inside the set. The smallest nonempty zero-sum subset has eleven elements.

## References

- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.claim`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.result`
- Dependency: [D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction](BanakhRavskyConstruction.md)
