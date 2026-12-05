# Domination in finite lattice comaximal graphs

## Abstract

Coatom meets and their downsets determine the domination number of the comaximal graph of every finite lattice.

**Definition 1.1 (The maximal-ideal radical).**

$$\forall L \in Type,\; [\operatorname{Lattice}\left(L\right)] [\operatorname{BoundedOrder}\left(L\right)] \operatorname{radical}\left(L\right) = \{x : L \mid \forall I \in \operatorname{OrderIdeal}\left(L\right),\; \operatorname{IsMaximal}\left(I\right) \Rightarrow x \in I\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.radical` (`✓ std3`).

*Citation.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

An order ideal is a nonempty downset closed under finite joins. The radical is their intersection over the maximal proper ideals, with the whole lattice as the empty intersection.

**Definition 1.2 (Vertices of the reduced graph).**

$$\forall L \in Type,\; [\operatorname{Lattice}\left(L\right)] [\operatorname{BoundedOrder}\left(L\right)] \operatorname{Vertex}\left(L\right) = \{x : L \mid x \ne \operatorname{top}\left(L\right) \land \left(\neg x \in \operatorname{radical}\left(L\right)\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.Vertex` (`✓ std3`).

*Citation.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

The graph omits the greatest element and the elements of the radical.

**Definition 1.3 (Join adjacency).**

$$\forall L \in Type,\; [\operatorname{Lattice}\left(L\right)] [\operatorname{BoundedOrder}\left(L\right)] \forall x \in \operatorname{Vertex}\left(L\right),\; \forall y \in \operatorname{Vertex}\left(L\right),\; \operatorname{Adj}\left(\operatorname{graph}\left(L\right), x, y\right) \Leftrightarrow \left(x \ne y \land \operatorname{sup}\left(\operatorname{val}\left(x\right), \operatorname{val}\left(y\right)\right) = \operatorname{top}\left(L\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.graph` (`✓ std3`).

*Citation.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

Two distinct vertices are adjacent when their lattice join is the greatest element.

**Definition 1.4 (Meet of all coatoms).**

$$\forall L \in Type,\; [\operatorname{Lattice}\left(L\right)] [\operatorname{BoundedOrder}\left(L\right)] [\operatorname{Finite}\left(L\right)] \operatorname{coatomMeet}\left(L\right) = \operatorname{inf}\left(\{c : L \mid \operatorname{IsCoatom}\left(c\right)\}, id\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.coatomMeet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

The meet of an empty set of coatoms is the greatest element.

**Definition 1.5 (Vertices below a lattice element).**

$$\forall L \in Type,\; [\operatorname{Lattice}\left(L\right)] [\operatorname{BoundedOrder}\left(L\right)] [\operatorname{Finite}\left(L\right)] \forall m \in L,\; \operatorname{downset}\left(L, m\right) = \{x : \operatorname{Vertex}\left(L\right) \mid \operatorname{val}\left(x\right) \le m\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.downset` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

The downset counts only elements that occur as vertices of the reduced graph.

**Definition 1.6 (Nonempty coatom seeds).**

$$\forall L \in Type,\; [\operatorname{Lattice}\left(L\right)] [\operatorname{BoundedOrder}\left(L\right)] \forall S \in \operatorname{Finset}\left(\operatorname{Vertex}\left(L\right)\right),\; \operatorname{IsSeed}\left(L, S\right) \Leftrightarrow \left(\operatorname{Nonempty}\left(S\right) \land \left(\forall c \in \operatorname{Vertex}\left(L\right),\; c \in S \Rightarrow \operatorname{IsCoatom}\left(\operatorname{val}\left(c\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.IsSeed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

A seed is a nonempty finite set of coatom vertices.

**Definition 1.7 (Size of the seed and downset union).**

$$\forall L \in Type,\; [\operatorname{Lattice}\left(L\right)] [\operatorname{BoundedOrder}\left(L\right)] [\operatorname{Finite}\left(L\right)] \forall S \in \operatorname{Finset}\left(\operatorname{Vertex}\left(L\right)\right),\; \operatorname{cost}\left(L, S\right) = \operatorname{card}\left(S\right) + \operatorname{card}\left(\operatorname{downset}\left(L, \operatorname{inf}\left(S, val\right)\right) \setminus S\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.cost` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

The difference excludes any seed vertex already counted in the first term.

**Theorem 1.8 (Exact domination number and attainment).**

$$\forall L \in Type,\; [\operatorname{Lattice}\left(L\right)] [\operatorname{BoundedOrder}\left(L\right)] [\operatorname{Finite}\left(L\right)] \operatorname{radical}\left(L\right) = \operatorname{Iic}\left(\operatorname{coatomMeet}\left(L\right)\right) \land \left(\left(\forall c \in L,\; \operatorname{IsCoatom}\left(c\right) \Rightarrow \left(\operatorname{Nonempty}\left(\operatorname{Vertex}\left(L\right)\right) \Rightarrow \left(c \ne \operatorname{top}\left(L\right) \land \left(\neg c \in \operatorname{radical}\left(L\right)\right)\right)\right)\right) \land \left(\left(\operatorname{IsEmpty}\left(\operatorname{Vertex}\left(L\right)\right) \Rightarrow \operatorname{dominationNumber}\left(\operatorname{graph}\left(L\right)\right) = 0\right) \land \left(\left(\forall S \in \operatorname{Finset}\left(\operatorname{Vertex}\left(L\right)\right),\; \operatorname{IsSeed}\left(L, S\right) \Rightarrow \operatorname{IsNDominatingSet}\left(\operatorname{graph}\left(L\right), \operatorname{cost}\left(L, S\right), S \cup \operatorname{downset}\left(L, \operatorname{inf}\left(S, val\right)\right)\right)\right) \land \left(\operatorname{Nonempty}\left(\operatorname{Vertex}\left(L\right)\right) \Rightarrow \left(\operatorname{dominationNumber}\left(\operatorname{graph}\left(L\right)\right) = \operatorname{sInf}\left(\{n : Nat \mid \exists S \in \operatorname{Finset}\left(\operatorname{Vertex}\left(L\right)\right),\; \operatorname{IsSeed}\left(L, S\right) \land n = \operatorname{cost}\left(L, S\right)\}\right) \land \left(\exists S \in \operatorname{Finset}\left(\operatorname{Vertex}\left(L\right)\right),\; \operatorname{IsSeed}\left(L, S\right) \land \operatorname{IsNDominatingSet}\left(\operatorname{graph}\left(L\right), \operatorname{dominationNumber}\left(\operatorname{graph}\left(L\right)\right), S \cup \operatorname{downset}\left(L, \operatorname{inf}\left(S, val\right)\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.result` (`✓ std3`). ∎

*Resolves.* `Problems/mehdi-nezhad-2026-finite-lattice-comaximal-domination` (proved) by `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mehdi-nezhad-2026-finite-lattice-comaximal-domination","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

Every ideal in a finite lattice is generated by the join of all its elements. The maximal proper ideals are exactly the principal ideals of coatoms. The ideal intersection is therefore the principal downset of the meet of all coatoms. When the reduced vertex set is nonempty, every coatom is a vertex.

A vertex outside the downset of the seed meet fails to lie below a seed coatom and is adjacent to it. Choose a minimum dominating set with the greatest possible number of coatoms. Replacing a noncoatom that has a neighbor in the set by a coatom above it preserves domination, so every selected noncoatom is isolated within the set. If the set contains no coatom, two vertices with incomparable sets of coatoms above them can be replaced by two coatoms. The coatom types must therefore be nested. A coatom above a vertex of smallest type then has no neighbor in the set, contradicting domination.

The selected coatoms form a nonempty seed. Each selected noncoatom lies below all of them. A vertex below the seed meet can have no neighbor in the dominating set, since it shares a coatom upper bound with every member. Thus the minimum dominating set is the seed together with the vertex downset below its meet.

For explicit order and meet tables, search the states reachable from the greatest lattice element by transitions that meet with one coatom. Shortest-path length gives the smallest seed size at each state, since repeated coatoms can be deleted. At a coatom state the seed is that singleton and the overlap contributes one. At every other reachable proper state the overlap is empty. Count the vertices below each state and take the least resulting cost. For n lattice elements and k coatoms, this takes O(n^2 + nk) table operations, including the order comparisons for the coatoms and downsets.

In the diamond M3 the three atoms are the three coatom vertices, and every singleton seed costs one. In the subspace lattice of the binary three-dimensional vector space the seven planes are the coatoms and the radical consists only of the zero space. Each plane contains three lines so a singleton costs four. Two distinct planes meet in a line and give cost three. Larger seeds have cost at least three. For each plane there are two distinct lines outside it whose meet is zero, so each maximal ideal is nonprime.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.IsSeed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.coatomMeet`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.cost`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.downset`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.radical`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.result`
- Dependency: [D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination](../../../ConceptDynamics/GraphColoring/GraphCoverDomination.md)
