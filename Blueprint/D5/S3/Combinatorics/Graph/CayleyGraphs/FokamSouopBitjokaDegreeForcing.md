# Degree forcing in finite abelian Cayley graphs

## Abstract

A finite family of integer relation lattices determines degree forcing above maximum degree plus two.

**Definition 1.1 (Generator slots and arc colors).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Pattern`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Pattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index all d slots by Fin d. An involution on the slots records additive inverses. Each arc is colored by a slot, and reversing an arc gives the inverse color. A slot may be absent from the arc colors.

**Definition 1.2 (Relation lattice).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.relations`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.relations` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In each connected component, choose a root and one walk from it to each vertex. Write the vertex label as the sum of the coordinate vectors along the walk. The relation lattice R is the integer span of the inverse-slot sums and, for each arc, the head label minus the tail label minus the color vector.

**Definition 1.3 (Universal quotient).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Quotient`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Quotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient Q is the integer lattice on the d slots modulo R. Project the coordinate vectors and the walk labels to get the generators and provisional vertex labels.

**Definition 1.4 (Passing a pattern).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Passes`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Passes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The slots are nonzero and pairwise distinct in Q. Within each component, distinct vertices have distinct labels and the difference across a distinct nonadjacent pair avoids every slot.

**Definition 1.5 (Connected finite extension).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.HasExtension`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.HasExtension` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite connected graph on at least N vertices contains F by an induced embedding and admits an induced embedding into the Cayley graph of a finite abelian group. Its connection set is symmetric and omits zero, and every host neighborhood has exactly d vertices. This degree equals the size of the connection set.

**Definition 1.6 (Unbounded orders).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Unbounded`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Unbounded` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

There is a connected finite extension for every lower bound N at the given degree.

**Definition 1.7 (Nontrivial degree forcing).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Forces`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Forces` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The degree is at least the maximum degree of F and a threshold N excludes all connected finite extensions of order at least N at that degree.

**Theorem 1.8 (Unboundedness and infinite quotients).**

$$\operatorname{Unbounded}\left(F, d\right) \Leftrightarrow (\exists p \in \operatorname{Pattern}\left(F, d\right),\; \operatorname{Passes}\left(p\right) \land \operatorname{Infinite}\left(\operatorname{Q}\left(p\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.unbounded_iff_exists_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

Let F be any finite simple graph and d any natural number. There are finitely many patterns because the slots and arcs are finite and the walks are fixed before the patterns are chosen. Write Q(p) for the quotient of pattern p, and R(p) for its relation lattice.

A host labels all slots by its connection set and colors the arcs by the induced embedding. The slot map factors through the relation lattice. Telescoping along the chosen walks identifies the images of vertex labels with differences from the respective roots. The four tests follow from the host labels and the induced adjacency condition.

After translating a vertex of the connected extension to zero, each vertex of the extension lies in the image of the quotient map. When that quotient is finite, its order bounds the order of the whole connected extension. The maximum of the finite pattern orders supplies a uniform bound if all passing quotients are finite.

In an infinite passing quotient, translate the components successively. For each previously placed vertex and each vertex of the next component, zero and the slot values each forbid one translation. A choice outside the finite forbidden set gives a globally induced placement.

Split the quotient into its free and finite torsion factors. Keep the torsion factor and reduce the free coordinates modulo a common integer greater than the target order and the absolute coordinates of the finitely many nonzero differences to be preserved. A nonzero free coordinate of any such vector survives, and a nonzero torsion coordinate survives unchanged. The finite image has at least the requested order. The slot images generate it, so the entire Cayley graph gives a connected finite extension. Isolated vertices are single components and the empty graph needs no translations.

**Theorem 1.9 (Unboundedness and lattice rank).**

$$\operatorname{Unbounded}\left(F, d\right) \Leftrightarrow (\exists p \in \operatorname{Pattern}\left(F, d\right),\; \operatorname{Passes}\left(p\right) \land \operatorname{rank}\left(\operatorname{R}\left(p\right)\right) < d)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.unbounded_iff_exists_rank_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

The quotient of the free integer lattice on d slots is finite exactly when R has rank d. The separation tests are finitely many lattice membership tests on vectors and their differences.

**Theorem 1.10 (The single-degree criterion).**

$$(\exists d \in \mathbb{N},\; \operatorname{maxDegree}\left(F\right) + 2 < d \land \operatorname{Forces}\left(F, d\right)) \Leftrightarrow (\forall p \in \operatorname{Pattern}\left(F, d_{0}\right),\; \operatorname{Passes}\left(p\right) \Rightarrow \operatorname{rank}\left(\operatorname{R}\left(p\right)\right) = d_{0})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

At degree d + 1 take the product of the given host group with the cyclic group of order two. Keep the horizontal connection set and add the vertical involution. The zero layer is induced, so every connected extension available at degree d is still available at degree d + 1.

Let d₀ be the maximum degree of F plus three. An unbounded family at d₀ rules out degree forcing at every degree at least d₀. If all passing relation lattices at d₀ have full rank, a uniform order threshold gives degree forcing there. The full-rank condition also holds when no pattern passes.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Forces`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.HasExtension`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Passes`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Pattern`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Quotient`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Unbounded`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.relations`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.unbounded_iff_exists_infinite`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.unbounded_iff_exists_rank_lt`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaPrescribedOrders](FokamSouopBitjokaPrescribedOrders.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree](SquareGridDegree.md)
