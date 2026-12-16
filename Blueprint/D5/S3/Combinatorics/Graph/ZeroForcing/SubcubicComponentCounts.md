# White counts by complement component

## Abstract

A complement component contributes its internal successful sets and the outside extensions of its eligible residues.

**Definition 1.1 (Internal successful sets).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.internal`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.internal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

In the ambient graph Hᶜ, a white set W is successful if its initial blue complement V ∖ W can turn every vertex blue by ordinary zero forcing. At each step a blue vertex colors its unique white neighbor blue. An internal successful set of rank k is such a set W of size k contained in the specified connected component of H.

**Definition 1.2 (Internal successful sets with a common complement neighbor).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.extendible`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.extendible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

An extendible set is an internal successful white set whose vertices have a common neighbor in H. At rank two these are the eligible pairs.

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

Let H be subcubic and have order at least five. A white set is a successful internal pair for a component C of H exactly when it consists of two distinct vertices of C and an initially blue vertex of C outside the pair is adjacent in H to exactly one of them. That vertex forces the other member in Hᶜ, and the remaining singleton succeeds. This localizes the distinguishing-source argument in Kishore, §2, to one complement component.

**Theorem 1.8 (A productive triple has a unique center).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_center_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_center_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

In a subcubic H, a successful white pair has at most two common H-neighbors by the twin argument in Kishore, §2, Lemma 3. With two common H-neighbors for a successful white triple, the first force on the triple would supply a third common neighbor for its retained pair. Hence a productive triple has a unique center.

**Theorem 1.9 (An upper bound for component quadruples).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.quadruples_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.quadruples_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

For subcubic H, the rank-four contribution of a component is at most (n−4)t, where n is the ambient order and t counts productive triples internal to that component. This is the component form of the quadruple bound in Kishore, §2, Lemma 3. The first force leaves a productive triple, and its target lies outside that triple and its unique center.

**Theorem 1.10 (Productive triples are bounded by component order).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_le_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_le_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

In a subcubic H, each productive triple is the full H-neighborhood of a center inside its component. Distinct triples have distinct centers, giving the component-order bound.

**Theorem 1.11 (Multiplicity bounds for pairs in productive triples).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_pair_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_pair_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

For one component of a subcubic H, each productive triple contains three pairs and each such pair occurs in at most two productive triples by Kishore, §2, Lemma 3. Thus 3t ≤ 2s for t productive triples and s distinct pairs in them. Every such pair is eligible by heredity of success and the common neighbor supplied by the center.

**Theorem 1.12 (Lower bound from productive-pair incidences).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.productive_incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

For subcubic H of ambient order n ≥ 5, fix one component with s productive pairs, t productive triples, and rank-three contribution x. The component adaptation of Kishore, §2, Lemma 4(1), gives (n−4)s + 3t ≤ 3x. Each productive pair extends to a successful triple by every vertex outside the pair and an associated productive center, and a pair in two productive triples admits every extension outside the pair. Each extension contributes to the fixed component because it contains the pair.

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
