# A real midpoint example outside the proposed classification

## Abstract

A real midpoint example outside the proposed classification.

**Definition 1.1 (The set in Example 3).**

Lean statement: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.paperSet`

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.paperSet` (`✓ std3`).

*Citation.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Use the real images of the powers of two with exponents from zero through n minus one and their translates by one minus two to the power n.

**Definition 1.2 (Real dilation).**

Lean statement: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.dilate`

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.dilate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Multiply each element by r and take the finite image.

**Definition 1.3 (Banakh and Ravsky's Problem 9).**

$$\forall (D:\operatorname{Finset}\left(\mathbb{R}\right)) (n:\mathbb{N}), \operatorname{Decomposable}\left(D\right)\implies 2\leq n\implies \operatorname{z}\left(D\right)=n\implies n=\frac{\left\lVert D \right\rVert}{2}\implies \exists (r:\mathbb{R}), D=\operatorname{dilate}\left(\operatorname{paperSet}\left(n\right), r\right)$$

*Formalization.* `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.claim` (`✓ std3`).

*Citation.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

Problem 9 asks for a real dilation of the set in Example 3 whenever the least nonempty zero-sum size is n, the cardinality is 2n and n is at least two.

**Theorem 1.4 (Refutation of Problem 9).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.result` (`✓ std3`). ∎

*Resolves.* `Problems/banakh-ravsky-2019-problem-9` (refuted) by `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"banakh-ravsky-2019-problem-9","declaration_gid":"D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Taras Banakh and Alex Ravsky (2019). *Zero-sum subsets of decomposable sets in Abelian groups*. DOI: [10.48550/arXiv.1903.03577](https://doi.org/10.48550/arXiv.1903.03577). URL: <https://arxiv.org/abs/1903.03577v3>.

*Commentary.*

The real image of the construction at k = 1 has eight elements and least nonempty zero-sum size four. Its five positive and three negative elements rule out every nonzero scale of the comparison set, which has four elements of each sign. The scale zero gives the singleton containing zero.

## References

- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.claim`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.dilate`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.paperSet`
- Truth anchor: `D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.result`
- Dependency: [D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction](BanakhRavskyConstruction.md)
