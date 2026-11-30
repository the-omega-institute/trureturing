# A tree that fails metric perfection

## Abstract

A 17-vertex tree has bounded-geodesic clique number nine and chromatic number four at (4, 8).

**Definition 1.1 (Bounded geodesics).**

$$\forall V \in \mathrm{Type},\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall a \in V,\; \forall b \in V,\; \forall p \in \operatorname{Walk}\left(G, a, b\right),\; \forall d \in \mathrm{Nat},\; (\operatorname{Geodesic}\left(p, d\right)) \Leftrightarrow ((\operatorname{length}\left(p\right) = \operatorname{dist}\left(G, a, b\right)) \land (\operatorname{length}\left(p\right) \le d))$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.Geodesic` (`✓ std3`).

*Citation.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7>.

*Commentary.*

A bounded geodesic is a native graph walk whose length equals the distance between its endpoints and is at most d. A walk attaining the distance is a path. An endpoint pair with no walk cannot supply a geodesic.

**Definition 1.2 (Bounded-geodesic cliques).**

$$\forall V \in \mathrm{Type},\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; \forall S \in \operatorname{Finset}\left(V\right),\; (\operatorname{MetricClique}\left(G, k, d, S\right)) \Leftrightarrow (\forall U \in \operatorname{Finset}\left(V\right),\; (U \subseteq S) \Rightarrow ((\operatorname{card}\left(U\right) = k) \Rightarrow (\exists a \in V,\; \exists b \in V,\; \exists p \in \operatorname{Walk}\left(G, a, b\right),\; (\operatorname{Geodesic}\left(p, d\right)) \land (\forall x \in V,\; (x \in U) \Rightarrow (x \in \operatorname{support}\left(p\right))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.MetricClique` (`✓ std3`).

*Citation.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7>.

*Commentary.*

Each k-element subset of S must lie on the support of one bounded geodesic. Its endpoints and the geodesic may vary with the subset.

**Definition 1.3 (Proper colorings for bounded geodesics).**

$$\forall V \in \mathrm{Type},\; [\operatorname{DecidableEq}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; \forall c \in \mathrm{Nat},\; \forall f \in V \to \operatorname{Fin}\left(c\right),\; (\operatorname{Proper}\left(G, k, d, f\right)) \Leftrightarrow (\forall a \in V,\; \forall b \in V,\; \forall p \in \operatorname{Walk}\left(G, a, b\right),\; (\operatorname{Geodesic}\left(p, d\right)) \Rightarrow (\forall j \in \operatorname{Fin}\left(c\right),\; \operatorname{card}\left(\operatorname{filter}\left((\lambda x : V \mapsto \operatorname{f}\left(x\right) = j), \operatorname{toFinset}\left(\operatorname{support}\left(p\right)\right)\right)\right) < k))$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.Proper` (`✓ std3`).

*Citation.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7>.

*Commentary.*

On every bounded geodesic each color appears on strictly fewer than k distinct vertices. The support is converted to a finite set before counting. Fin c labels the c colors.

**Definition 1.4 (Admissible positive color counts).**

$$\forall V \in \mathrm{Type},\; [\operatorname{DecidableEq}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; \forall c \in \mathrm{Nat},\; (\operatorname{HasColoring}\left(G, k, d, c\right)) \Leftrightarrow ((0 < c) \land (\exists f \in V \to \operatorname{Fin}\left(c\right),\; \operatorname{Proper}\left(G, k, d, f\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.HasColoring` (`✓ std3`).

*Citation.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7>.

*Commentary.*

A positive count c is admissible when a proper coloring into Fin c exists. The least admissible count is the chromatic number in Definition 1.1.

**Definition 1.5 (Attainable clique cardinalities).**

$$\forall V \in \mathrm{Type},\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall k \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; \operatorname{CliqueSize}\left(G, k, d\right) = \{n : \mathrm{Nat} \mid \exists S \in \operatorname{Finset}\left(V\right),\; (\operatorname{MetricClique}\left(G, k, d, S\right)) \land (\operatorname{card}\left(S\right) = n)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.CliqueSize` (`✓ std3`).

*Citation.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7>.

*Commentary.*

The set contains the cardinalities of all finite cliques. Its greatest element is the clique number on a finite graph.

**Definition 1.6 (The universal assertion of Question 6.7).**

$$(claim) \Leftrightarrow (\forall V \in \mathrm{Type},\; \forall W \in \mathrm{Type},\; [\operatorname{Finite}\left(V\right)], [\operatorname{Finite}\left(W\right)], [\operatorname{Nonempty}\left(W\right)], [\operatorname{DecidableEq}\left(W\right)], \forall T \in \operatorname{SimpleGraph}\left(V\right),\; \forall H \in \operatorname{SimpleGraph}\left(W\right),\; \forall e \in \operatorname{Embedding}\left(W, V\right),\; (\operatorname{IsTree}\left(T\right)) \Rightarrow ((\forall a \in W,\; \forall b \in W,\; (\operatorname{Adj}\left(H, a, b\right)) \Leftrightarrow (\operatorname{Adj}\left(T, e\left(a\right), e\left(b\right)\right))) \Rightarrow (\forall k \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; (1 \le d) \Rightarrow ((2 \le k) \Rightarrow ((k \le d + 1) \Rightarrow (\exists w \in \mathrm{Nat},\; \exists x \in \mathrm{Nat},\; (\operatorname{IsGreatest}\left(\operatorname{CliqueSize}\left(H, k, d\right), w\right)) \land ((\operatorname{IsLeast}\left(\{c : \mathrm{Nat} \mid \operatorname{HasColoring}\left(H, k, d, c\right)\}, x\right)) \land (x = \operatorname{NatDiv}\left(w + (k - 2), k - 1\right)))))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.claim` (`✓ std3`).

*Citation.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7>.

*Commentary.*

Question 6.7, arXiv:2601.04351v2, page 21. “Are all finite trees k, d-perfect for all positive integers k, d?” Definition 3.1, page 8, uses positive d and 2 ≤ k ≤ d + 1. The embedding e presents any nonempty induced subgraph H of T up to relabeling by preserving and reflecting adjacency. The premise Nonempty(W) requires H to have a vertex. All distances in the extrema are taken in H. Since k ≥ 2, the natural quotient NatDiv(w + (k - 2), k - 1) is the ceiling of w divided by k - 1.

**Theorem 1.7 (A 17-vertex counterexample).**

$$\neg (\forall V \in \mathrm{Type},\; \forall W \in \mathrm{Type},\; [\operatorname{Finite}\left(V\right)], [\operatorname{Finite}\left(W\right)], [\operatorname{Nonempty}\left(W\right)], [\operatorname{DecidableEq}\left(W\right)], \forall T \in \operatorname{SimpleGraph}\left(V\right),\; \forall H \in \operatorname{SimpleGraph}\left(W\right),\; \forall e \in \operatorname{Embedding}\left(W, V\right),\; (\operatorname{IsTree}\left(T\right)) \Rightarrow ((\forall a \in W,\; \forall b \in W,\; (\operatorname{Adj}\left(H, a, b\right)) \Leftrightarrow (\operatorname{Adj}\left(T, e\left(a\right), e\left(b\right)\right))) \Rightarrow (\forall k \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; (1 \le d) \Rightarrow ((2 \le k) \Rightarrow ((k \le d + 1) \Rightarrow (\exists w \in \mathrm{Nat},\; \exists x \in \mathrm{Nat},\; (\operatorname{IsGreatest}\left(\operatorname{CliqueSize}\left(H, k, d\right), w\right)) \land ((\operatorname{IsLeast}\left(\{c : \mathrm{Nat} \mid \operatorname{HasColoring}\left(H, k, d, c\right)\}, x\right)) \land (x = \operatorname{NatDiv}\left(w + (k - 2), k - 1\right)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/cody-detore-2026-question-6-7-refutation` (refuted) by `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cody-detore-2026-question-6-7-refutation","declaration_gid":"D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Brent Cody and Rose Detore (2026). *Metric general position extensions of classical graph invariants and perfection*. DOI: [10.48550/arXiv.2601.04351](https://doi.org/10.48550/arXiv.2601.04351). URL: <https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7>.

*Commentary.*

Four paths of four edges share one endpoint. The parent edges give a simple graph on 17 vertices with 16 edges. An edge bound and a strict descent toward each target certify the native distances and connectedness, so the graph is a tree. Every geodesic meets at most two arms. Any set of ten or more vertices contains vertices from three arms, and a fourth vertex extends those three to a four-subset that no geodesic contains. Two complete arms and the hub lie on a length-eight geodesic and form a clique of size nine. In a three-coloring some color repeats within each four-vertex arm. Two of the four repeated colors agree, and the geodesic joining those arms' leaves contains the four same-colored vertices. Any coloring with fewer colors could be relabeled into three colors. Coloring by depth modulo four works because a geodesic is contained in two arms and their hub. The chromatic number is therefore four. The identity embedding takes the entire tree as its own induced subgraph, and the hub supplies a vertex. The assertion would give four equal to the ceiling of nine divided by three.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.CliqueSize`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.Geodesic`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.HasColoring`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.MetricClique`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.Proper`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/Geodesics](../MutualVisibility/Geodesics.md)
