# White counts by complement component

## Abstract

A complement component contributes its internal successful sets and the outside extensions of its eligible residues.

**Definition 1.1 (Internal successful sets).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.internal`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.internal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Count successful white sets entirely contained in the component, using ordinary zero forcing in the ambient graph.

**Definition 1.2 (Internal successful sets with a common complement neighbor).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.extendible`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.extendible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

An extendible set forces in the ambient graph and has a common neighbor in the complement. At rank two these are the eligible pairs.

**Theorem 1.3 (The exact contribution of a component).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.component_count_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.component_count_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

At rank k plus one with k at least two, the contribution equals the internal count plus the number of extendible sets of size k times the number of outside vertices. Each outside extension recovers its residue by intersecting with the component. Conversely the residue of a first force lies in the contributing component. Every outside vertex is a valid target from a common neighbor of the residue.

**Theorem 1.4 (Productive triples in a subcubic complement).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_productive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_productive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

The extendible triples are exactly the successful internal triples that constitute the full complement neighborhood of a vertex.

**Theorem 1.5 (Singletons initialize the internal count).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

At ambient order at least five and complement maximum degree at most three, every vertex of the component gives a successful singleton.

**Theorem 1.6 (Internal extensions use internal sources).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

After the singleton stage, an internal set can be constructed from an internal successful residue and a legal first force whose source and target both belong to the component.

**Theorem 1.7 (Successful internal pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

At ambient order at least five, a pair is successful precisely when a source from its component sees exactly one of its vertices in the complement.

**Theorem 1.8 (A productive triple has a unique center).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_center_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_center_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

A successful pair has at most two common complement neighbors. With two centers for a productive triple, the first force on that triple would supply a third common neighbor for its retained pair.

**Theorem 1.9 (An upper bound for component quadruples).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.quadruples_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.quadruples_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Each contributing quadruple is a productive triple plus a target outside the triple and its unique center. The number of possible targets is the ambient order minus four.

**Theorem 1.10 (Productive triples are bounded by component order).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_le_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_le_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Every productive triple is the full neighborhood of one of the component vertices.

**Theorem 1.11 (Multiplicity bounds for pairs in productive triples).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_pair_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_pair_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Each productive triple contains three pairs, and an eligible pair belongs to at most two productive triples. Every productive pair is eligible.

**Theorem 1.12 (Lower bound from productive-pair incidences).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Each productive pair extends to a successful triple by every vertex outside the pair and an associated productive center. A pair in two productive triples admits every extension outside the pair. Double-counting the incidences with successful triples gives the lower bound.

**Definition 1.13 (Successful sets on the component graph).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.localFamily`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.localFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Start from all singletons and apply the internal first-force rule on the component graph. The parameter k indexes sets of size k plus one.

**Definition 1.14 (Local sets with an outside extension).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.localResidues`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.localResidues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Filter the local successful sets by the existence of a common neighbor in the component graph.

**Theorem 1.15 (Exact component counts from an isomorphic graph).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.component_count_of_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.component_count_of_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

At ambient order at least five and complement maximum degree at most three, the component contribution at rank k plus two equals its isomorphic graph's local count plus its local residue count at rank k plus one times the number of outside vertices. Here k is at least one. The isomorphism preserves the internal first-force rule and common-neighbor condition. A nonempty internal set has all its common neighbors inside the same component.

**Theorem 1.16 (Conditional minimum at order 35).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.order35_minimum_of_component_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.order35_minimum_of_component_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

If every complement component passes the rank-three score test at ambient orders five through 34, then 35 is the least order with a strict failure. The conclusion uses the order-35 witness and the separate low-order and rank exclusions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.component_count_of_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.component_count_succ`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.extendible`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.internal`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.localFamily`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.localResidues`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_pair`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_internal_succ`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.mem_productive`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.order35_minimum_of_component_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_center_unique`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_incidence`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_le_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_pair_bounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.quadruples_le`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity](SubcubicLogConcavity.md)
