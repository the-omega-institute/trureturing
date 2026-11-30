# Metric perfection and two subcolors

## Abstract

The (3,2)-perfect graphs are exactly the graphs admitting a two-coloring whose monochromatic connected components are cliques.

**Definition 1.1 (Equality on one graph).**

$$\forall V \in \mathrm{Type},\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall b \in \mathrm{Bool},\; \operatorname{PerfectionEquality}\left(G, b\right) \Leftrightarrow (\exists w \in \mathrm{Nat},\; \exists x \in \mathrm{Nat},\; \operatorname{IsGreatest}\left(\operatorname{CliqueSize}\left(G, 3, 2\right), w\right) \land \left(\operatorname{IsLeast}\left(\{c : \mathrm{Nat} \mid \operatorname{HasColoring}\left(G, 3, 2, c\right) \lor \left(b = \mathrm{true} \land \left(\operatorname{IsEmpty}\left(V\right) \land c = 0\right)\right)\}, x\right) \land x = \operatorname{NatDiv}\left(w + 1, 2\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.PerfectionEquality` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2>.

*Commentary.*

Vertices form a type V in any universe. The clique sizes are the cardinalities of finite sets whose every three-element subset lies on a shortest path of length at most two. A clique in the set-based sense has at most four vertices, so this gives the same greatest cardinality on any vertex type. The admissible palettes are the positive counts of Definition 1.1, with zero also admitted exactly when b is true and V is empty. A positive palette has fewer than three vertices of any one color on each bounded geodesic. Natural division of omega plus one by two is the ceiling of omega divided by two.

**Definition 1.2 (Two subcolors).**

$$\forall V \in \mathrm{Type},\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{ClusterBicolorable}\left(G\right) \Leftrightarrow (\exists f \in V \to \operatorname{Fin}\left(2\right),\; \forall i \in \operatorname{Fin}\left(2\right),\; \forall C \in \operatorname{ConnectedComponent}\left(\operatorname{induce}\left(G, \{v : V \mid f\left(v\right) = i\}\right)\right),\; \operatorname{IsClique}\left(\operatorname{induce}\left(G, \{v : V \mid f\left(v\right) = i\}\right), \operatorname{supp}\left(C\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.ClusterBicolorable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2>.

*Commentary.*

Fin 2 supplies two labels, either of which can be unused. For a label i, the graph induced on its color class has its own connected components. Every pair of distinct vertices in the support of each component is adjacent.

**Theorem 1.3 (Classification of (3,2)-perfect graphs).**

$$\forall V \in \mathrm{Type},\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; ((\forall s \in \operatorname{Set}\left(V\right),\; \operatorname{Nonempty}\left(s\right) \Rightarrow \operatorname{PerfectionEquality}\left(\operatorname{induce}\left(G, s\right), \mathrm{false}\right)) \Leftrightarrow \operatorname{ClusterBicolorable}\left(G\right)) \land \left(((\forall s \in \operatorname{Set}\left(V\right),\; \operatorname{PerfectionEquality}\left(\operatorname{induce}\left(G, s\right), \mathrm{true}\right)) \Leftrightarrow \operatorname{ClusterBicolorable}\left(G\right)) \land \left(\neg (\forall s \in \operatorname{Set}\left(V\right),\; \operatorname{PerfectionEquality}\left(\operatorname{induce}\left(G, s\right), \mathrm{false}\right))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.result` (`✓ std3`). ∎

*Resolves.* `Problems/cody-detore-2026-question-66` (proved) by `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cody-detore-2026-question-66","declaration_gid":"D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2>.

*Commentary.*

Question 6.6 of arXiv:2601.04351v2 asks which graphs are (3,2)-perfect. Definition 3.1 tests the equality in every induced graph, with all distances computed in that induced graph. A three-vertex set on a geodesic of length at most two induces a path. In a (3,2)-clique on five vertices, a nonedge would force each of the other three vertices to be adjacent to both ends of the nonedge. Those three vertices would have to be pairwise nonadjacent, contradicting the requirement that they induce a path. On a nonempty graph the clique ceiling is one if there is no induced three-vertex path and two otherwise. A color class has no induced three-vertex path exactly when its connected components are cliques. The two-coloring restricts to every induced subgraph. Conversely, testing the whole graph gives a coloring with at most two colors when it is nonempty. The empty graph admits the empty coloring. Its clique number is zero and its least positive palette is one, so it satisfies the equality precisely when the zero palette is admitted.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.ClusterBicolorable`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.PerfectionEquality`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.result`
- Dependency: [D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation](CodyDetoreQuestion67Refutation.md)
