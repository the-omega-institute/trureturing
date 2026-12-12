# Degree forcing in finite abelian Cayley graphs

## Abstract

A finite family of integer relation lattices determines degree forcing above maximum degree plus two.

**Definition 1.1 (Generator slots and arc colors).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Pattern`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Pattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index all d slots by Fin d. An involution on the slots records additive inverses. Each arc is colored by a slot, and reversing an arc gives the inverse color. A slot may be absent from the arc colors.

**Definition 1.2 (Slot lattice).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Lattice`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Lattice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The free integer lattice on the slots is the function space from Fin d to the integers.

**Definition 1.3 (Walk sum).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.walkSum`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.walkSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The empty walk has sum zero. Each step adds the coordinate unit vector for its arc color.

**Definition 1.4 (Relation lattice).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.relations`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.relations` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix a root in each component and a walk from it to each vertex. The relation lattice R is the integer span of the inverse-slot sums and, for each arc, the rooted walk sum at the head minus the rooted walk sum at the tail minus the color vector.

**Definition 1.5 (Universal quotient).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Quotient`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Quotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient Q is the slot lattice modulo R.

**Definition 1.6 (Quotient slot).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.slot`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.slot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The slot indexed by i is the image in Q of the coordinate unit vector at i.

**Definition 1.7 (Quotient vertex label).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.label`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.label` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The label of a vertex is the image in Q of its rooted walk sum.

**Definition 1.8 (Passing a pattern).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Passes`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Passes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The slots are nonzero and pairwise distinct in Q. Within each component, distinct vertices have distinct labels and the difference across a distinct nonadjacent pair avoids every slot.

**Definition 1.9 (Exact Cayley degree).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.ExactDegree`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.ExactDegree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set S in an additive abelian group, every neighborhood in the simple additive Cayley graph on S has natural cardinality d.

**Definition 1.10 (Connected finite extension).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.HasExtension`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.HasExtension` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite connected simple graph on at least N vertices contains F by an induced embedding and admits an induced embedding into the Cayley graph of a finite abelian group. The host has exact degree d, and its connection set is symmetric and omits zero. Under these conditions the degree equals the size of the connection set.

**Definition 1.11 (Unbounded orders).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Unbounded`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Unbounded` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

There is a connected finite extension for every lower bound N at the given degree.

**Definition 1.12 (Nontrivial degree forcing).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Forces`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Forces` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The degree is at least the maximum degree of F and a threshold N excludes all connected finite extensions of order at least N at that degree.

**Theorem 1.13 (Unboundedness and infinite quotients).**

$$\forall V \in Type_{u},\; \forall F \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Finite}\left(V\right)] \forall d \in \mathbb{N},\; (\operatorname{Unbounded}\left(F, d\right) \Leftrightarrow (\exists p \in \operatorname{Pattern}\left(F, d\right),\; \operatorname{Passes}\left(p\right) \land \operatorname{Infinite}\left(\operatorname{Q}\left(p\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.unbounded_iff_exists_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

There are finitely many patterns because the slots and arcs are finite.

A host labels all slots by its connection set and colors the arcs by the induced embedding. The slot map factors through the relation lattice. Telescoping along the chosen walks identifies the images of vertex labels with differences from the respective roots. The four tests follow from the host labels and the induced adjacency condition.

After translating a vertex of the connected extension to zero, each vertex of the extension lies in the image of the quotient map. When that quotient is finite, its order bounds the order of the whole connected extension. If every passing quotient is finite, take one plus the supremum of their orders as the exclusion threshold, with supremum zero when none passes.

In an infinite passing quotient, translate the components successively. For each previously placed vertex and each vertex of the next component, zero and the slot values each forbid one translation. A choice outside the finite forbidden set gives a globally induced placement.

Split the quotient into its free and finite torsion factors. Keep the torsion factor and reduce the free coordinates modulo a common integer greater than the target order and the absolute coordinates of the finitely many nonzero differences to be preserved. A nonzero free coordinate of any such vector survives, and a nonzero torsion coordinate survives unchanged. The finite image has at least the requested order. The slot images generate it, so the entire Cayley graph gives a connected finite extension. Isolated vertices are single components and the empty graph needs no translations.

**Theorem 1.14 (Unboundedness and lattice rank).**

$$\forall V \in Type_{u},\; \forall F \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Finite}\left(V\right)] \forall d \in \mathbb{N},\; (\operatorname{Unbounded}\left(F, d\right) \Leftrightarrow (\exists p \in \operatorname{Pattern}\left(F, d\right),\; \operatorname{Passes}\left(p\right) \land \left(\operatorname{rank}_{\mathbb{Z}}\right)\left(\operatorname{R}\left(p\right)\right) < d))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.unbounded_iff_exists_rank_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

Mathlib's criterion for finite quotients of finite-rank free integer modules gives finiteness exactly when R has rank d. The separation tests are finitely many lattice membership tests on vectors and their differences.

**Theorem 1.15 (The single-degree criterion).**

$$\forall V \in Type_{u},\; \forall F \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(F\right)\right)] ((\exists d \in \mathbb{N},\; \operatorname{maxDegree}\left(F\right) + 2 < d \land \operatorname{Forces}\left(F, d\right)) \Leftrightarrow (\forall p \in \operatorname{Pattern}\left(F, \operatorname{maxDegree}\left(F\right) + 3\right),\; \operatorname{Passes}\left(p\right) \Rightarrow \left(\operatorname{rank}_{\mathbb{Z}}\right)\left(\operatorname{R}\left(p\right)\right) = \operatorname{maxDegree}\left(F\right) + 3))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.result` (`✓ std3`). ∎

*Resolves.* `Problems/fokam-souop-bitjoka-2026-degree-forcing-lattice` (proved) by `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fokam-souop-bitjoka-2026-degree-forcing-lattice","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

At degree d + 1 take the product of the given host group with the cyclic group of order two. Keep the horizontal connection set and add the vertical involution. The zero layer is induced, so every connected extension available at degree d is still available at degree d + 1.

Unbounded orders at maximum degree plus three rule out forcing at that degree and every higher degree. With bounded orders at that degree, the exclusion threshold gives forcing there.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.ExactDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Forces`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.HasExtension`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Lattice`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Passes`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Pattern`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Quotient`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.Unbounded`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.label`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.relations`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.slot`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.unbounded_iff_exists_infinite`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.unbounded_iff_exists_rank_lt`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.walkSum`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaPrescribedOrders](FokamSouopBitjokaPrescribedOrders.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree](SquareGridDegree.md)
