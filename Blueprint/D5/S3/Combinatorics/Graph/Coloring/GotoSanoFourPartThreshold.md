# Three colors on four equal parts

## Abstract

The three-color defect threshold and greatest minimum all-rebel utility on four equal parts.

**Definition 1.1 (Same-color neighbors).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.vertexDefect`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.vertexDefect` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yuki Goto and Yoshio Sano (2026). *The fashion game on complete multipartite graphs*. DOI: [10.48550/arXiv.2612.25267](https://doi.org/10.48550/arXiv.2612.25267). URL: <https://arxiv.org/abs/2612.25267v1>.

*Commentary.*

On Mathlib's complete equipartite graph with four parts of size s, defect counts the neighbors with the vertex's own color. A coloring is any map from Fin 4 × Fin s to Fin 3.

**Definition 1.2 (All-rebel utility).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.allRebelUtility`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.allRebelUtility` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yuki Goto and Yoshio Sano (2026). *The fashion game on complete multipartite graphs*. DOI: [10.48550/arXiv.2612.25267](https://doi.org/10.48550/arXiv.2612.25267). URL: <https://arxiv.org/abs/2612.25267v1>.

*Commentary.*

The utility is the integer count of differently colored neighbors minus the count of same-colored neighbors. Each vertex has 3s neighbors, so its utility equals 3s minus twice its defect.

**Theorem 1.3 (Exact defect threshold and attained maximum of minimum utility).**

$$\forall s:\mathbb{N}, (\forall d:\mathbb{N}, (\exists c:\operatorname{C}\left(s\right), \forall v:\operatorname{V}\left(s\right), \operatorname{D}\left(c, v\right)\le d) \iff 3s\le4d) \land (0<s \implies \operatorname{IsGreatest}\left(\{u\in\mathbb{Z}\mid \exists c:\operatorname{C}\left(s\right), \operatorname{IsLeast}\left(\operatorname{range}\left(\operatorname{U}\left(c\right)\right), u\right)\}, 3s-2\operatorname{h}\left(s\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.exact_threshold_and_allRebel_utility` (`✓ std3`). ∎

*Resolves.* `Problems/goto-sano-four-part-all-rebel` (proved) by `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.exact_threshold_and_allRebel_utility`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"goto-sano-four-part-all-rebel","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.exact_threshold_and_allRebel_utility","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yuki Goto and Yoshio Sano (2026). *The fashion game on complete multipartite graphs*. DOI: [10.48550/arXiv.2612.25267](https://doi.org/10.48550/arXiv.2612.25267). URL: <https://arxiv.org/abs/2612.25267v1>.

*Commentary.*

For every natural s, write V(s) for Fin 4 × Fin s, C(s) for maps from V(s) to Fin 3, and h(s) for floor((3s + 3)/4) in the naturals. Write D(c,v) for vertex defect and U(c) for the integer utility function of a coloring c. The set in the second conjunct consists of the least values of the ranges of those utility functions.

Count the colors in each part to form a four-by-three matrix. Every row sums to s. At each occupied cell the same-color neighbors are the entries of its column in the other three rows. Under the assumption 4d < 3s, the row and column support constraints and the bound on the total column mass force 3s ≤ 4d, a contradiction.

Color h(s) vertices of each of the first two parts with color 0 and h(s) vertices of each of the last two with color 1. Give all remaining vertices color 2. Their respective defects are h(s) and 3(s − h(s)), with the latter applying to vertices of color 2 when that color is used. This proves the upper bound. On nonempty graphs, maximizing the least utility is equivalent to minimizing the greatest defect.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.allRebelUtility`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.exact_threshold_and_allRebel_utility`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.vertexDefect`
