# Structural exclusion of the tight Desargues candidate

## Abstract

Tight degree counting and Fourier separation exclude the Desargues graph at order 30 and degree six.

**Definition 1.1 (Two-element vertex labels).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.Pair`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.Pair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Pair is the subtype of finite subsets of Fin 5 with cardinality two. These subsets label the vertices on each sheet of the bipartite Kneser graph.

**Definition 1.2 (Petersen graph on the labels).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.Petersen`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.Petersen` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two labels are adjacent exactly when their two-element subsets are disjoint.

**Definition 1.3 (Desargues graph).**

$$D = \operatorname{BipartiteDoubleCover}\left(\operatorname{KG}\left(5, 2\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.desargues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

Each sheet consists of the two-element subsets of a five-element set. Edges join disjoint pairs on opposite sheets. In Proposition 4.11, complementing the three-element subsets of the middle layers of the five-cube gives this graph.

**Lemma 1.4 (Ten labels per sheet).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.card_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.card_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are ten two-element subsets of a five-element set.

**Lemma 1.5 (Twenty Desargues vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.desargues_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.desargues_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two disjoint copies of the label set give twenty vertices.

**Lemma 1.6 (Desargues graph degree).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.desargues_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.desargues_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each vertex has three neighbors on the opposite sheet.

**Lemma 1.7 (Petersen graph degree).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.petersen_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.petersen_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each Petersen vertex has three neighbors. They are the pairs in the complement of its label.

**Lemma 1.8 (Uniqueness of a common neighbor).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.petersen_common_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.petersen_common_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct Petersen vertices, any two common neighbors coincide.

**Lemma 1.9 (Paths within each sheet).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.part_paths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.part_paths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

For any two labels on a sheet there is an intermediate label that shares a neighbor with each endpoint. This gives a walk of length four in the double cover between the two vertices on that sheet.

**Lemma 1.10 (Cyclicity at order thirty).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.cyclic_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.cyclic_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite additive abelian group of cardinality thirty admits an additive equivalence with ZMod 30. Cauchy's theorem gives elements of orders two, three and five. Their sum has order thirty by commutativity and coprimality, so it generates the group.

**Theorem 1.11 (No tight induced Cayley embedding).**

$$\forall A \in Type,\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Finite}\left(A\right)] \forall S \in \operatorname{Finset}\left(A\right),\; \operatorname{Card}\left(A\right) = 30 \land \operatorname{Card}\left(S\right) = 6 \land \operatorname{Admissible}\left(S\right) \Rightarrow \operatorname{IsEmpty}\left(\operatorname{IndEmb}\left(D, \operatorname{Cay}\left(A, S\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

The quantifier ranges over all finite additive commutative groups A and finite connection sets S that omit zero and are closed under negation. IndEmb is the type of adjacency-preserving and adjacency-reflecting injections.

Fokam Souop and Bitjoka's Theorem 5.1 gives the SAT exclusion. Zixuan He gives a structural proof in Theorem 1 of A hand proof of the tight Desargues obstruction at order 30 (Zenodo v1.0, DOI 10.5281/zenodo.24765786). He uses a cyclotomic trace and rules out an order-ten part-preserving automorphism through its faithful action on the five ground points. See the tight Desargues candidate dossier for Problem 2.

The order forces the host group to be cyclic. Tight degree counting makes the ten omitted vertices independent and fixes the number of omitted neighbors at every occupied vertex. The Lean proof uses the nonzero coefficient at frequency ten over the field of order 211 to rule out steps divisible by three. The finite-field residue identities then force the omitted vertices to form one coset modulo three.

The other two cosets are the sheets. Distinct vertices on one sheet have Petersen adjacency exactly when they have no common neighbor in the occupied image. Translation within the coset preserves this relation. Two of the three steps at a vertex can be chosen from distinct inverse classes. Their commuting square gives two distinct common neighbors to a pair of distinct Petersen vertices, a contradiction.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.Pair`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.Petersen`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.card_pair`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.cyclic_equiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.desargues`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.desargues_degree`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.desargues_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.part_paths`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.petersen_common_unique`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.petersen_degree`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.result`
- Dependency: [D5/S3/Combinatorics/Graph/Products/CayleyIndependence](../Products/CayleyIndependence.md)
