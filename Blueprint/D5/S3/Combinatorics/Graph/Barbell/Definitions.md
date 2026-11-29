# Equal-Clique Barbells and Their Arithmetic Candidate Sets

## Abstract

The least order of an inclusion-maximal detour different-distance set in a barbell.

Problem 4.3 (page 13) asks “Determine ddD for lollipops, barbells and tadpoles, and both numbers for grids, sunlets, snakes and generalized Petersen graphs.” Here the D in ddD is a subscript. For the barbells of Theorem 2.8 (page 6), write d for m−1 and L for n+1. Each clique has d+1 vertices and the bridge has L edges, including the case of no interior vertex.

**Definition 1.1 (Vertex labels).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \operatorname{Vertex}\left(d, L\right)=\operatorname{Sum}\left(\operatorname{Fin}\left(d\right), \operatorname{Sum}\left(\operatorname{Fin}\left(L+1\right), \operatorname{Fin}\left(d\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The three summands are the left nonattachment vertices, the bridge from 0 through L, and the right nonattachment vertices.

**Definition 1.2 (Barbell adjacency).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, L\right)), \forall (y:\operatorname{Vertex}\left(d, L\right)), \operatorname{Adj}\left(\operatorname{barbell}\left(d, L\right), x, y\right) \iff x \neq y \land (((((\operatorname{onLeft}\left(x\right)) \lor (\operatorname{position}\left(x\right)=0)) \land ((\operatorname{onLeft}\left(y\right)) \lor (\operatorname{position}\left(y\right)=0)) \land \neg (\operatorname{onRight}\left(x\right)) \land \neg (\operatorname{onRight}\left(y\right))) \lor (((\operatorname{onRight}\left(x\right)) \lor (\operatorname{position}\left(x\right)=L)) \land ((\operatorname{onRight}\left(y\right)) \lor (\operatorname{position}\left(y\right)=L)) \land \neg (\operatorname{onLeft}\left(x\right)) \land \neg (\operatorname{onLeft}\left(y\right)))) \lor (\neg (\operatorname{onLeft}\left(x\right)) \land \neg (\operatorname{onLeft}\left(y\right)) \land \neg (\operatorname{onRight}\left(x\right)) \land \neg (\operatorname{onRight}\left(y\right)) \land ((\operatorname{position}\left(x\right)+1=\operatorname{position}\left(y\right)) \lor (\operatorname{position}\left(y\right)+1=\operatorname{position}\left(x\right)))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.barbell` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Within either clique every pair of distinct vertices is adjacent. The attachments are bridge vertices 0 and L. On the bridge only consecutive indices are adjacent.

**Definition 1.3 (Native simple-walk lengths).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, L\right)), \forall (y:\operatorname{Vertex}\left(d, L\right)), \operatorname{pathLengths}\left(x, y\right)=\operatorname{Set.ofPred}(\lambda (r:\mathbb{N}), \exists (p:\operatorname{Walk}\left(\operatorname{barbell}\left(d, L\right), x, y\right)), \operatorname{IsPath}\left(p\right) \land \operatorname{length}\left(p\right)=r)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.pathLengths` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The support of a native simple walk has no repeated vertices. Length counts edges.

**Definition 1.4 (Detour distance).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, L\right)), \forall (y:\operatorname{Vertex}\left(d, L\right)), \operatorname{detourDistance}\left(x, y\right)=\operatorname{sSup}\left(\operatorname{pathLengths}\left(x, y\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.detourDistance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The nil walk gives zero on the diagonal. The maximum is attained at all endpoints.

**Definition 1.5 (Detour different-distance sets).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (S:\operatorname{Finset}\left(\operatorname{Vertex}\left(d, L\right)\right)), \operatorname{IsDDD}\left(S\right) \iff S \neq \emptyset \land S \neq \operatorname{univ}\left(\operatorname{Vertex}\left(d, L\right)\right) \land (\forall (w:\operatorname{Vertex}\left(d, L\right)), \forall (x:\operatorname{Vertex}\left(d, L\right)), \forall (y:\operatorname{Vertex}\left(d, L\right)), (\neg (w \in S) \land x \in S \land y \in S \land x \neq y) \implies \operatorname{detourDistance}\left(w, x\right) \neq \operatorname{detourDistance}\left(w, y\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.IsDDD` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Definition 1.1 requires a nonempty proper set for which every outside vertex distinguishes every two distinct selected vertices.

**Definition 1.6 (Orders of maximal sets).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \operatorname{maximalOrders}\left(d, L\right)=\operatorname{Set.ofPred}(\lambda (r:\mathbb{N}), \exists (S:\operatorname{Finset}\left(\operatorname{Vertex}\left(d, L\right)\right)), \operatorname{IsDDD}\left(S\right) \land (\forall (T:\operatorname{Finset}\left(\operatorname{Vertex}\left(d, L\right)\right)), (\operatorname{IsDDD}\left(T\right) \land S \subseteq T) \implies T \subseteq S) \land \operatorname{card}\left(S\right)=r)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.maximalOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Maximality quantifies over all detour different-distance supersets.

**Definition 1.7 (Clamped bridge coordinate).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, L\right)), \operatorname{position}\left(x\right)=\operatorname{ite}\left(\operatorname{onLeft}\left(x\right), 0, \operatorname{ite}\left(\operatorname{onRight}\left(x\right), L, \operatorname{bridgeIndex}\left(x\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.position` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

On a bridge vertex bridgeIndex is the natural index of that vertex.

**Definition 1.8 (Left nonattachment test).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, L\right)), \operatorname{onLeft}\left(x\right) \iff \operatorname{isInl}\left(x\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.onLeft` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The test is true exactly in the first summand.

**Definition 1.9 (Right nonattachment test).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, L\right)), \operatorname{onRight}\left(x\right) \iff \operatorname{isRightmostSummand}\left(x\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.onRight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The test is true exactly in the rightmost summand.

**Definition 1.10 (Detour formula).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, L\right)), \forall (y:\operatorname{Vertex}\left(d, L\right)), \operatorname{detourFormula}\left(x, y\right)=\operatorname{ite}\left(x=y, 0, \operatorname{max}\left(\operatorname{position}\left(x\right), \operatorname{position}\left(y\right)\right)-\operatorname{min}\left(\operatorname{position}\left(x\right), \operatorname{position}\left(y\right)\right)+\operatorname{ite}\left((\operatorname{onLeft}\left(x\right)) \lor (\operatorname{onLeft}\left(y\right)), d, 0\right)+\operatorname{ite}\left((\operatorname{onRight}\left(x\right)) \lor (\operatorname{onRight}\left(y\right)), d, 0\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.detourFormula` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For distinct endpoints the length is d within one nonattachment class, d+i from the left class to bridge index i, d+L−i from the right class to i, 2d+L between classes, and the absolute index difference within the bridge. A simple walk cannot cross a bridge cut twice. An end clique can contribute nonattachment vertices only if an endpoint lies there. The longest walks join clique walks that visit all clique vertices to the consecutive bridge subwalk.

**Definition 1.11 (Bridge subset generator).**

$$\forall (L:\mathbb{N}), \forall (T:\operatorname{Finset}\left(\mathbb{N}\right)), T \in \operatorname{bridgePointSets}\left(L\right) \iff ((T=\emptyset) \lor ((\exists (a:\mathbb{N}), a \leq L \land T=\left\{a\right\}))) \lor ((\exists (a:\mathbb{N}), \exists (q:\mathbb{N}), \exists (h:\mathbb{N}), 1 \leq h \land \operatorname{Odd}\left(q\right) \land a+q\cdot h \leq L \land T=\operatorname{image}\left((\lambda (i:\mathbb{N}), a+q\cdot i), \operatorname{Icc}\left(0, h\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.bridgePointSets` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Consecutive selected indices have odd gaps because an even gap forces an intervening midpoint. The midpoint of the outer vertices of a consecutive triple is its middle vertex, so consecutive gaps are equal.

**Definition 1.12 (Adjoining side labels).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (T:\operatorname{Finset}\left(\mathbb{N}\right)), \forall (l:Bool), \forall (b:Bool), \operatorname{withSides}\left(d, L, T, l, b\right)=\operatorname{intImage}\left(T\right) \cup \operatorname{ite}\left(l, \left\{-d\right\}, \emptyset\right) \cup \operatorname{ite}\left(b, \left\{L+d\right\}, \emptyset\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.withSides` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The map intImage regards each natural index as an integer.

**Definition 1.13 (Allowed integer labels).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \operatorname{labels}\left(d, L\right)=\left\{-d\right\} \cup \left\{L+d\right\} \cup \operatorname{Icc}\left(0, L\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.labels` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

A side label represents a selected nonattachment vertex of its clique.

**Definition 1.14 (Arithmetic admissibility).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (S:\operatorname{Finset}\left(\mathbb{Z}\right)), \operatorname{admissible}\left(d, L, S\right) \iff S \neq \emptyset \land ((-d \in S) \implies \neg (0 \in S)) \land ((L+d \in S) \implies \neg (L \in S)) \land (\forall (x:\mathbb{Z}), \forall (y:\mathbb{Z}), \forall (k:\mathbb{Z}), (x \in \operatorname{labels}\left(d, L\right) \land y \in \operatorname{labels}\left(d, L\right) \land x \in S \land y \in S \land k \in \operatorname{Icc}\left(0, L\right) \land 2\cdot k=x+y) \implies k \in S)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.admissible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The two endpoint exclusions come from an outside vertex in each end clique. A bridge vertex sees the absolute difference from an integer label, so a collision between distinct labels forces their midpoint into the selected set.

**Definition 1.15 (Decidable admissibility).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (S:\operatorname{Finset}\left(\mathbb{Z}\right)), \operatorname{Decidable}\left(\operatorname{admissible}\left(d, L, S\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.admissibleDecidable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The midpoint test ranges over finitely many pairs of labels and bridge indices.

**Definition 1.16 (Admissible candidates).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (S:\operatorname{Finset}\left(\mathbb{Z}\right)), S \in \operatorname{candidates}\left(d, L\right) \iff \operatorname{admissible}\left(d, L, S\right) \land (\exists (T:\operatorname{Finset}\left(\mathbb{N}\right)), \exists (l:Bool), \exists (b:Bool), T \in \operatorname{bridgePointSets}\left(L\right) \land S=\operatorname{withSides}\left(d, L, T, l, b\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.candidates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The generator has all empty or singleton bridge choices and all odd-step progressions within the bridge, combined with independent choices for the two side labels.

**Definition 1.17 (Maximal candidates).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (S:\operatorname{Finset}\left(\mathbb{Z}\right)), S \in \operatorname{maximalCandidates}\left(d, L\right) \iff S \in \operatorname{candidates}\left(d, L\right) \land (\forall (T:\operatorname{Finset}\left(\mathbb{Z}\right)), (T \in \operatorname{candidates}\left(d, L\right) \land S \subseteq T) \implies S=T)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.maximalCandidates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Every arithmetic extension lifts to a graph extension using the existing representatives on selected sides. In the reverse direction, injectivity on a detour different-distance set makes every strict graph extension a strict arithmetic extension.

**Definition 1.18 (Orders of maximal candidates).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \operatorname{candidateOrders}\left(d, L\right)=\operatorname{image}\left(card, \operatorname{maximalCandidates}\left(d, L\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.candidateOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Each admissible graph set has at most one vertex per side and therefore has the same cardinality as its image.

**Definition 1.19 (Arithmetic minimum).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \operatorname{arithmeticNumber}\left(d, L\right)=\operatorname{ite}\left(\operatorname{candidateOrders}\left(d, L\right) \neq \emptyset, \operatorname{min}\left(\operatorname{candidateOrders}\left(d, L\right)\right), 0\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.arithmeticNumber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The bridge interval alone is an inclusion-maximal candidate for d at least two.

**Definition 1.20 (Vertex compression).**

$$\forall (d:\mathbb{N}), \forall (L:\mathbb{N}), \forall (x:\operatorname{Vertex}\left(d, L\right)), \operatorname{label}\left(x\right)=\operatorname{ite}\left(\operatorname{onLeft}\left(x\right), -d, \operatorname{ite}\left(\operatorname{onRight}\left(x\right), L+d, \operatorname{position}\left(x\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Barbell/Definitions.label` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The middle case in the vertex sum uses the bridge position with its integer coercion.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.IsDDD`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.admissible`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.admissibleDecidable`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.arithmeticNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.barbell`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.bridgePointSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.candidateOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.candidates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.detourDistance`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.detourFormula`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.label`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.labels`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.maximalCandidates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.maximalOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.onLeft`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.onRight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.pathLengths`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.position`
- Truth anchor: `D5/S3/Combinatorics/Graph/Barbell/Definitions.withSides`
