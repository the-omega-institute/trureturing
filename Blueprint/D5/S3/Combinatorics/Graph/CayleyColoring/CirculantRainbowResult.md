# Positive answer to Question 6.7 for circulant graphs

## Abstract

An absolute degree surplus above half the order guarantees a generator-based rainbow two-coloring on every finite cyclic Cayley presentation.

Let n be a positive natural number and S a finite subset of ZMod n. Write R for representations, U for the full cyclic group, M for missing, and B for smallTargets. In the endpoint S is an arbitrary set, automatically finite because n is positive. The source is Question 6.7, page 12 of arXiv:2609.11437v1.

**Definition 1.1 (Missing nonzero shifts).**

$$t\in M(S)\iff t\neq0\land \neg(t\in S)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.missing` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

These are precisely the nonadjacent displacements.

**Definition 1.2 (Missing shifts with few representations).**

$$t\in B(S,r)\iff t\in M(S)\land|R(S,t)|\le r$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.smallTargets` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The level cutoff is a natural number r.

**Theorem 1.3 (Uniform real surplus for all positive cyclic orders).**

$$\exists C\in\mathbb{R},\forall n\in\mathbb{N},n>0\implies\forall S\subseteq\operatorname{ZMod}(n),\neg(0\in S)\implies(\forall x\in S,-x\in S)\implies\frac{n}{2}+C\le |S|\implies\operatorname{GeneratorBasedRC2}(S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.result` (`✓ std3`). ∎

*Resolves.* `Problems/barat-boyadzhiyska-freschi-2026-circulant-rainbow` (proved) by `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barat-boyadzhiyska-freschi-2026-circulant-rainbow","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The quantifier on C precedes n and S. A finite cyclic graph with the fixed inverse-closed zero-free generator set has degree |S| at every vertex by CayleyGridDegree.cayley_regular and Mathlib ncard_neighborSet. The endpoint uses the original GeneratorBasedRC2 predicate of BaratBoyadzhiyskaFreschiQuestion67Refutation. For a natural surplus C, every displacement has at least 2C ordered representations. If the number of missing shifts with at most r representations is at most 25r for all r, fair independent colors have total failure mass below one by the exponential tail estimate. Otherwise take the largest violating cutoff. The structural theorem gives a symmetric periodic half-set with full period subgroup size m greater than 50C. Use its membership baseline and flip each inverse-class color independently with probability 1/sqrt(m). Complementing shifts contribute at most 16/m and all remaining missing shifts contribute at most 921600m exp(-sqrt(m)/2400). The threshold lemma makes their sum less than one. Avoiding all failures gives the desired coloring by the shift equivalence. The theorem proves existence of an absolute constant, and the optimal constant remains open. The general finite Cayley alternative has the independent negative answer in BaratBoyadzhiyskaFreschiQuestion67Refutation.result. [Question 6.7](https://arxiv.org/pdf/2609.11437v1#page=12).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.missing`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.smallTargets`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure](CirculantRainbowFailure.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowTail](CirculantRainbowTail.md)
