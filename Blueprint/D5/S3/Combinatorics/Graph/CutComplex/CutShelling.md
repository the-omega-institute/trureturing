# Ordered exchange for cut complexes

## Abstract

Cut-complex shellability is equivalent to ordered deleted-set exchange.

**Definition 1.1 (Absence of four-cycles).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.NoFourCycle`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.NoFourCycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two distinct vertices cannot have two distinct common neighbors. In a simple graph this excludes every four-cycle, including a cycle with chords.

**Definition 1.2 (Disconnected deleted sets).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.DisconnectedSet`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.DisconnectedSet` (`✓ std3`).

*Citation.* Himanshu Chandrakar (2025). *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*. DOI: [10.48550/arXiv.2512.21755](https://doi.org/10.48550/arXiv.2512.21755). URL: <https://arxiv.org/pdf/2512.21755v3>.

*Commentary.*

A deleted set T has k vertices and the induced graph G[T] is disconnected.

**Definition 1.3 (Faces and facets of the cut complex).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.cutFaces`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.cutFaces` (`✓ std3`).

*Citation.* Himanshu Chandrakar (2025). *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*. DOI: [10.48550/arXiv.2512.21755](https://doi.org/10.48550/arXiv.2512.21755). URL: <https://arxiv.org/pdf/2512.21755v3>.

*Commentary.*

In Definition 2.5 a face is any subset of the complement of a disconnected deleted set. All these complements have the same cardinality, so they are exactly the facets. At k = 4 the facets are the complements of the disconnected induced four-sets. A witness with empty complement contributes the empty face. The face family is void when the graph has no disconnected deleted set of size k.

**Definition 1.4 (A ridge shelling of all facets).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.HasCutShelling`

*Formalization.* `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.HasCutShelling` (`✓ std3`).

*Citation.* Himanshu Chandrakar (2025). *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*. DOI: [10.48550/arXiv.2512.21755](https://doi.org/10.48550/arXiv.2512.21755). URL: <https://arxiv.org/pdf/2512.21755v3>.

*Commentary.*

The order enumerates every facet exactly once. Each facet has |V| − k vertices. For each earlier facet Fᵢ and later facet Fⱼ there is a facet Fₗ before Fⱼ with Fₗ ∩ Fⱼ = Fⱼ ∖ {w} for some w ∈ Fⱼ ∖ Fᵢ. This is the ridge criterion in §2.3.1. The void complex is shellable by the order of length zero.

**Theorem 1.5 (Shellability is equivalent to ordered deleted-set exchange).**

Lean statement: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Himanshu Chandrakar (2025). *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*. DOI: [10.48550/arXiv.2512.21755](https://doi.org/10.48550/arXiv.2512.21755). URL: <https://arxiv.org/pdf/2512.21755v3>.

*Commentary.*

The cut complex is shellable exactly when the disconnected deleted sets admit a linear order in which, for each S before T, there is a U before T and a vertex w ∈ S ∖ T such that U ∖ T = {w}.

Order the facets by their corresponding deleted sets. Complementation is a bijection onto all facets. It gives Uᶜ ∩ Tᶜ = Tᶜ ∖ {w}, with w ∈ Tᶜ ∖ Sᶜ, so this order satisfies the ridge condition.

Conversely, order deleted sets by the positions of their complements in the facet shelling. The ridge witness gives w ∈ Tᶜ ∖ Sᶜ = S ∖ T, and its ridge identity then gives U ∖ T = {w}. An empty facet order pulls back to the order on the empty deleted-set family.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.DisconnectedSet`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.HasCutShelling`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.NoFourCycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.cutFaces`
- Truth anchor: `D5/S3/Combinatorics/Graph/CutComplex/CutShelling.hasCutShelling_iff_exists_exchange_order`
