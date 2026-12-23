# A simple-graph counterexample to Ilić’s Randić bound

## Abstract

Connected simple graphs can have a line-graph Randić index below a quarter of their edge count.

**Definition 1.1 (Ilić’s universal assertion for simple graphs).**

$$claim \Leftrightarrow (\forall V \in \mathrm{Type},\; [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{Connected}\left(G\right)) \Rightarrow ((2 \le \operatorname{card}\left(\operatorname{edgeSet}\left(G\right)\right)) \Rightarrow (\frac{\operatorname{card}\left(\operatorname{edgeSet}\left(G\right)\right)}{4} < \operatorname{R}\left(\operatorname{L}\left(G\right)\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.claim` (`✓ std3`).

*Citation.* Aleksandar Ilić (2026). *A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures*. DOI: [10.48550/arXiv.2612.04870](https://doi.org/10.48550/arXiv.2612.04870). URL: <https://arxiv.org/pdf/2612.04870v1>.

*Commentary.*

The second question of Problem 3.5 concerns connected finite simple graphs with at least two edges. L denotes the ordinary line graph. R sums over unordered edges the reciprocal square root of the product of their endpoint degrees.

**Theorem 1.2 (A family of simple counterexamples).**

$$\neg (\forall V \in \mathrm{Type},\; [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{Connected}\left(G\right)) \Rightarrow ((2 \le \operatorname{card}\left(\operatorname{edgeSet}\left(G\right)\right)) \Rightarrow (\frac{\operatorname{card}\left(\operatorname{edgeSet}\left(G\right)\right)}{4} < \operatorname{R}\left(\operatorname{L}\left(G\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/ilic-2026-problem-35-simple-line-randic` (refuted) by `D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ilic-2026-problem-35-simple-line-randic","declaration_gid":"D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Ilić (2026). *A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures*. DOI: [10.48550/arXiv.2612.04870](https://doi.org/10.48550/arXiv.2612.04870). URL: <https://arxiv.org/pdf/2612.04870v1>.

*Commentary.*

Start with a complete bipartite graph on parts of sizes k and n. Attach 3k two-edge paths with fresh vertices at every vertex of the n-part. The input graph has 7kn edges. Core edges and the two successive path edges give line-graph vertices of degrees n + 4k − 2, 4k, and 1. These labels identify the vertices of the actual line graph. The sum over ordered adjacent labels counts each unordered line-graph edge twice.

After division by kn, the contributions from two core edges, one core edge and one first path edge, two first path edges, and the two edges of a path are bounded by 1/2, 1/16, 9/8, and 1/16, respectively, when k is at least 576 and n is at least 576k. The core bound is strict, so the sum is strictly below 7/4. Taking k = 576 and n = 576 squared gives a finite counterexample.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.result`
