# A ten-element counterexample to the half-cardinality bound

## Abstract

A ten-element counterexample to the half-cardinality bound.

**Definition 1.1 (Banakh and Ravsky's Problem 5).**

$$\forall (D:\operatorname{Finset}\left(\mathbb{R}\right)), \operatorname{Decomposable}\left(D\right)\implies \operatorname{z}\left(D\right)\leq \frac{\left\lVert D \right\rVert}{2}$$

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.claim` (`✓ std3`).

*Citation.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Problem 5 asks for a universal half-cardinality bound over finite decomposable real sets. The singleton containing zero already violates the literal bound. The construction below gives a zero-free counterexample.

**Theorem 1.2 (Refutation of Problem 5).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.result` (`✓ std3`). ∎

*Resolves.* `Problems/banakh-ravsky-2019-problem-5` (refuted) by `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"banakh-ravsky-2019-problem-5","declaration_gid":"D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Take the real image of the integer construction at k = 3. Its ten distinct elements form a decomposable set. The least size of a nonempty zero-sum subset is six, which exceeds half the cardinality of the set.

## References

- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.claim`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.result`
- Dependency: [D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction](BanakhRavskyConstruction.md)
