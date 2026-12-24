# A pentagon obstruction to Hausmann Question 5.3

## Abstract

Seven pentagons of GP(7,2) refute the nonempty-parts and residual-bipartite readings of Hausmann Question 5.3.

**Definition 1.1 (The partition assertion under either scope condition).**

$$claim \Leftrightarrow \left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)][\operatorname{DecidableEq}\left(V\right)]\forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)]\left(\forall v \in V,\; \operatorname{degree}\left(G, v\right) \le 3\right) \Rightarrow \left(\left(\neg \left(\exists S \in \operatorname{Finset}\left(V\right),\; \operatorname{IsNClique}\left(G, 3, S\right)\right)\right) \Rightarrow \left(\exists L \in \operatorname{Set}\left(V\right),\; \exists R \in \operatorname{Set}\left(V\right),\; \operatorname{Disjoint}\left(L, R\right) \land \left(\operatorname{union}\left(L, R\right) = \operatorname{univ}\left(V\right) \land \left(\operatorname{IsIndepSet}\left(G, L\right) \land \left(\left(\left(\operatorname{Nonempty}\left(L\right) \land \operatorname{Nonempty}\left(R\right)\right) \lor \operatorname{Colorable}\left(\operatorname{induce}\left(G, R\right), 2\right)\right) \land \left(\forall C \in \operatorname{ConnectedComponent}\left(\operatorname{induce}\left(G, R\right)\right),\; \forall v \in V,\; v \in L \Rightarrow \operatorname{Colorable}\left(\operatorname{induce}\left(G, \operatorname{union}\left(\operatorname{image}\left(SubtypeVal, \operatorname{supp}\left(C\right)\right), \operatorname{singleton}\left(v\right)\right)\right), 2\right)\right)\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Will Hausmann (2026). *Weighted Max Cut in Subcubic Graphs*. URL: <https://arxiv.org/html/2611.05178v1>.

*Commentary.*

Question 5.3 in Section 5 of Will Hausmann's Weighted Max Cut in Subcubic Graphs asks for a partition of each finite triangle-free subcubic simple graph. The independent side L and the residual side R are disjoint and cover all vertices. For each connected component C of the induced graph on R and each vertex v in L, the graph induced by the vertices of C together with v must admit a two-coloring. https://arxiv.org/pdf/2611.05178v1#page=13

The displayed claim permits either two nonempty parts or a two-colorable induced graph on R, with the choice made for each input graph. The second branch allows empty parts and expresses the extra residual condition from the structural premise of Theorem 2.2. The local condition alone holds vacuously when L is empty and R is the whole vertex set.

**Theorem 1.2 (One graph rules out both scope conditions).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/hausmann-2026-question-5-3-refutation` (refuted) by `D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hausmann-2026-question-5-3-refutation","declaration_gid":"D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Will Hausmann (2026). *Weighted Max Cut in Subcubic Graphs*. URL: <https://arxiv.org/html/2611.05178v1>.

*Commentary.*

Use the labelled GP(7,2) on Fin 14 from HausmannQuestion54Refutation.counterGraph with its decidable adjacency. HausmannQuestion54Refutation.legal gives degree at most three and odd girth five. A triangle would yield a simple odd cycle of length three.

Write u_i = i and v_i = 7 + i, with subscripts taken modulo seven. For each i, the sequence u_i, u_(i+1), u_(i+2), v_(i+2), v_i closes to a pentagon. A pentagon meeting L at just one vertex has its other four vertices in one residual component. Adjoining that vertex restores an odd cycle. A pentagon missing L lies in one residual component. It violates the local test upon adjoining any vertex of a nonempty L, and it violates residual two-colorability directly when that condition is imposed.

Independence permits at most two vertices from L in a pentagon, so each of the seven pentagons must contain exactly two. Each outer vertex occurs three times and each inner vertex twice. If a and b count the vertices of L in the two layers, then 3a + 2b = 14. Each layer is a seven-cycle, so a and b are at most three. The equality forces a to be even and hence at most two, which gives 3a + 2b at most twelve.

Thus a single triangle-free subcubic graph excludes both readings. The weighted four-fifths inequality remains a separate question.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion54Refutation](HausmannQuestion54Refutation.md)
