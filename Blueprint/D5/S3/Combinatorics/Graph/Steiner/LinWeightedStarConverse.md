# The sharp cutoff for arithmetic progressions

## Abstract

An increasing arithmetic-progression palette gives identifiability of weighted-star probability mixtures exactly through size 2n − 2.

**Theorem 1.1 (Two distinct mixtures with the same pair-and-tail law).**

$$2 \cdot n - 1 \le m \Rightarrow \left(\left(\forall i \in \operatorname{Fin}\left(m\right),\; \operatorname{palette}\left(i\right) = a + h \cdot \operatorname{index}\left(i\right)\right) \Rightarrow \left(\exists mu \in \operatorname{Mass}\left(\operatorname{Profile}\left(n, m\right)\right),\; \exists nu \in \operatorname{Mass}\left(\operatorname{Profile}\left(n, m\right)\right),\; \operatorname{IsProbability}\left(\mathit{mu}\right) \land \left(\operatorname{IsProbability}\left(\mathit{nu}\right) \land \left(\mathit{mu} \ne \mathit{nu} \land \operatorname{law}\left(\mathit{palette}, \mathit{mu}\right) = \operatorname{law}\left(\mathit{palette}, \mathit{nu}\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.law_collision_of_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

For n = r + 2 leaves, use palette index i + π(i) at leaf i and take the pushforwards of the uniform laws on even and odd permutations π. This specializes the port construction of Lin's Remark C.2. The indices range from 0 to 2n − 2.

Fix the order of leaf selection. Exchanging the two permutation images at the first selected leaves interchanges the parity classes and preserves the reading. The sorted diagonal profile occurs only for the identity permutation. Equality of the sum of squared indices with the diagonal sum forces the sum of (i − π(i))² to vanish.

**Theorem 1.2 (Two distinct mixtures with the same full subtree-length law).**

$$2 \cdot n - 1 \le m \Rightarrow \left(\left(\forall i \in \operatorname{Fin}\left(m\right),\; \operatorname{palette}\left(i\right) = a + h \cdot \operatorname{index}\left(i\right)\right) \Rightarrow \left(\exists mu \in \operatorname{Mass}\left(\operatorname{Profile}\left(n, m\right)\right),\; \exists nu \in \operatorname{Mass}\left(\operatorname{Profile}\left(n, m\right)\right),\; \operatorname{IsProbability}\left(\mathit{mu}\right) \land \left(\operatorname{IsProbability}\left(\mathit{nu}\right) \land \left(\mathit{mu} \ne \mathit{nu} \land \operatorname{spanLaw}\left(\mathit{palette}, \mathit{mu}\right) = \operatorname{spanLaw}\left(\mathit{palette}, \mathit{nu}\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.spanLaw_collision_of_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

The cumulative length transformation carries the equal pair-and-tail laws to equal joint subtree-length laws. Both mixing masses are nonnegative and sum to one.

**Theorem 1.3 (Exact palette cutoff for affine lengths).**

$$0 < h \Rightarrow \left(\left(\forall i \in \operatorname{Fin}\left(m\right),\; \operatorname{palette}\left(i\right) = a + h \cdot \operatorname{index}\left(i\right)\right) \Rightarrow \left(\operatorname{InjectiveOnProbability}\left(\operatorname{spanLaw}\left(\mathit{palette}\right)\right) \Leftrightarrow m \le 2 \cdot n - 2\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.spanLaw_probability_injective_iff_of_affine` (`✓ std3`). ∎

*Resolves.* `Problems/lin-2026-weighted-star-mixtures` (proved) by `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.spanLaw_probability_injective_iff_of_affine` and `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanLaw_injective` and `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanSequence_eq_cumulative`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-weighted-star-mixtures","declaration_gid":"D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.spanLaw_probability_injective_iff_of_affine","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-weighted-star-mixtures","declaration_gid":"D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanLaw_injective","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-2026-weighted-star-mixtures","declaration_gid":"D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanSequence_eq_cumulative","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

Here the formula restricts injectivity to real masses on sorted profiles with nonnegative entries and total one. A positive affine step makes the palette strictly increasing. Up to size 2n − 2 every mixture is identified, and from size 2n − 1 the parity construction gives a collision. A positive start recovers the positive lengths in Lin's model. This gives a class and its exact affine threshold within the classification question in Section 6.1(4).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.law_collision_of_affine`
- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.spanLaw_collision_of_affine`
- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.spanLaw_probability_injective_iff_of_affine`
- Dependency: [D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans](LinWeightedStarSpans.md)
