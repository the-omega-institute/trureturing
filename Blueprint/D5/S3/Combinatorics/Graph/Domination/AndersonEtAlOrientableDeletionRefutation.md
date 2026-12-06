# A vertex deletion refutes Conjecture 2.7 on orientable total domination

## Abstract

Deleting the opposite square vertex lowers the upper orientable total domination number from five to three.

**Definition 1.1 (Orientations of a simple graph).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall arc \in (V \to V \to Prop),\; \operatorname{IsOrientation}\left(G, arc\right) \Leftrightarrow \left(\exists o \in \operatorname{Orientation}\left(G\right),\; o.arc = arc\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.IsOrientation` (`✓ std3`).

*Citation.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

The existing Orientation structure requires every edge to yield exactly one arc and every arc to lie over an edge. The relation arc is the arc field of that structure.

**Definition 1.2 (Validity of an orientation).**

$$\forall V \in Type,\; \forall arc \in (V \to V \to Prop),\; \operatorname{IsValid}\left(arc\right) \Leftrightarrow \left(\forall v \in V,\; \exists u \in V,\; arc\left(u, v\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.IsValid` (`✓ std3`).

*Citation.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

Every vertex has positive in-degree.

**Definition 1.3 (Total dominating sets).**

$$\forall V \in Type,\; \forall arc \in (V \to V \to Prop),\; \forall S \in \operatorname{Set}\left(V\right),\; \operatorname{TotalDominates}\left(arc, S\right) \Leftrightarrow \left(\forall v \in V,\; \exists u \in V,\; u \in S \land arc\left(u, v\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.TotalDominates` (`✓ std3`).

*Citation.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

Membership in the set gives no exemption from the in-neighbor requirement.

**Definition 1.4 (Minimum cardinality for one orientation).**

$$\forall V \in Type,\; \forall arc \in (V \to V \to Prop),\; \operatorname{totalDomination}\left(arc\right) = \operatorname{sInf}\left(\{n : Nat \mid \exists S \in \operatorname{Set}\left(V\right),\; \operatorname{TotalDominates}\left(arc, S\right) \land \operatorname{ncard}\left(S\right) = n\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.totalDomination` (`✓ std3`).

*Citation.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

On a finite graph in a valid orientation, the full vertex set total dominates and the infimum is attained.

**Definition 1.5 (Maximum over valid orientations).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{upperTotalDomination}\left(G\right) = \operatorname{sSup}\left(\{n : Nat \mid \exists arc \in (V \to V \to Prop),\; \operatorname{IsOrientation}\left(G, arc\right) \land \left(\operatorname{IsValid}\left(arc\right) \land \operatorname{totalDomination}\left(arc\right) = n\right)\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.upperTotalDomination` (`✓ std3`).

*Citation.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

The paper takes the maximum over valid orientations. Whenever a valid orientation exists on a finite graph, the supremum is attained.

**Definition 1.6 (Conjecture 2.7 on its whole domain).**

$$claim \Leftrightarrow \left(\forall V \in Type,\; \forall [\operatorname{Finite}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall v \in V,\; \operatorname{Connected}\left(G\right) \Rightarrow \left(\left(\neg \operatorname{IsAcyclic}\left(G\right)\right) \Rightarrow \left(\operatorname{Connected}\left(\operatorname{induce}\left(\{u : V \mid u \ne v\}, G\right)\right) \Rightarrow \left(\left(\neg \operatorname{IsAcyclic}\left(\operatorname{induce}\left(\{u : V \mid u \ne v\}, G\right)\right)\right) \Rightarrow \operatorname{upperTotalDomination}\left(G\right) \le \operatorname{upperTotalDomination}\left(\operatorname{induce}\left(\{u : V \mid u \ne v\}, G\right)\right) + 1\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.claim` (`✓ std3`).

*Citation.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

On page 7 of arXiv:2311.16307v1, Conjecture 2.7 reads “Let G be a graph in C and v ∈ V(G) such that G − v ∈ C. Then DOMₜ(G) ≤ DOMₜ(G − v) + 1.” The class C consists of the connected graphs containing a cycle. The Lean statement quantifies over finite simple graphs and uses induced vertex deletion.

**Definition 1.7 (The seven reference edges).**

$$edges = \left\{(0, 1), (1, 2), (2, 0), (0, 3), (3, 5), (5, 4), (4, 0)\right\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.edges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

The ordered pairs list each edge of the triangle and square once. The two cycles share vertex zero.

**Definition 1.8 (The underlying six-vertex simple graph).**

$$\forall u \in \operatorname{Fin}\left(6\right),\; \forall v \in \operatorname{Fin}\left(6\right),\; \operatorname{Adj}\left(graph, u, v\right) \Leftrightarrow \left((u, v) \in edges \lor (v, u) \in edges\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

Symmetrizing the seven pairs gives a loopless simple graph.

**Definition 1.9 (The deleted vertex).**

$$removed = 5$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.removed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

Vertex five is opposite the common vertex of the two cycles on the square.

**Definition 1.10 (The induced deletion).**

$$deletion = \operatorname{induce}\left(\{u : \operatorname{Fin}\left(6\right) \mid u \ne removed\}, graph\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.deletion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

The induced graph keeps the triangle and gives vertex zero two leaves, three and four.

**Theorem 1.11 (Exact negation of Conjecture 2.7).**

$$\neg \left(\forall V \in Type,\; \forall [\operatorname{Finite}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall v \in V,\; \operatorname{Connected}\left(G\right) \Rightarrow \left(\left(\neg \operatorname{IsAcyclic}\left(G\right)\right) \Rightarrow \left(\operatorname{Connected}\left(\operatorname{induce}\left(\{u : V \mid u \ne v\}, G\right)\right) \Rightarrow \left(\left(\neg \operatorname{IsAcyclic}\left(\operatorname{induce}\left(\{u : V \mid u \ne v\}, G\right)\right)\right) \Rightarrow \operatorname{upperTotalDomination}\left(G\right) \le \operatorname{upperTotalDomination}\left(\operatorname{induce}\left(\{u : V \mid u \ne v\}, G\right)\right) + 1\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/anderson-et-al-2023-orientable-total-domination-conjecture-2-7` (refuted) by `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"anderson-et-al-2023-orientable-total-domination-conjecture-2-7","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sarah E. Anderson; Tanja Dravec; Daniel Johnston; Kirsti Kuenzel (2023). *Orientable total domination in graphs*. DOI: [10.48550/arXiv.2311.16307](https://doi.org/10.48550/arXiv.2311.16307). URL: <https://arxiv.org/abs/2311.16307v1>.

*Commentary.*

Both graphs are connected and contain the triangle. The forward subset of reference edges encodes each orientation. The finite maximum uses minima from orientations with positive in-degree at every vertex. Every vertex subset is represented by a finset with the same cardinality. Lean checks that the finite extrema agree with the paper's definitions and evaluates them to five and three. The resulting strict inequality is 5 > 3 + 1.

Proposition 2.3 of Anderson, Dravec, Johnston and Kuenzel gives the five-vertex value. Blázsik and Nagy, arXiv:2411.04560v1, Theorem 1.3, give the six-vertex value because the witness is in their family F3. Retention of the conjecture in the journal version is unverified.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.IsOrientation`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.IsValid`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.TotalDominates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.deletion`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.removed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.totalDomination`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.upperTotalDomination`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients](../Coloring/OrientationCoefficients.md)
