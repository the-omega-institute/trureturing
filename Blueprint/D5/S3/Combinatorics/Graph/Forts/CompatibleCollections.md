# Abiad and Ghasemi Nezhad’s Question 1

## Abstract

A universal exponential lower bound for the number of forts characterizes uniform polynomial growth of compatible collections.

**Definition 1.1 (Finite fort family).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{forts}\left(G\right) = \operatorname{filter}\left(\operatorname{IsFort}\left(G\right), univ\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.forts` (`✓ std3`).

*Citation.* Aida Abiad and Sina Ghasemi Nezhad (2026). *Fort Abundance in Zero Forcing*. URL: <https://arxiv.org/abs/2609.11754v1>.

*Commentary.*

The filter uses the existing fort predicate on finite subsets. It requires nonemptiness and excludes exactly one neighbor inside the set at each outside vertex.

**Definition 1.2 (Forts with the empty set adjoined).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{emptyOrForts}\left(G\right) = \operatorname{insert}\left(\emptyset, \operatorname{forts}\left(G\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.emptyOrForts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aida Abiad and Sina Ghasemi Nezhad (2026). *Fort Abundance in Zero Forcing*. URL: <https://arxiv.org/abs/2609.11754v1>.

*Commentary.*

Its cardinality is one plus the number of forts.

**Definition 1.3 (Compatibility condition).**

$$\forall V \in Type,\; \forall C \in \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right),\; (\operatorname{IsCompatible}\left(C\right)) \Leftrightarrow ((\operatorname{Nonempty}\left(C\right)) \land (\forall A \in \operatorname{Finset}\left(V\right),\; (A \in C) \Rightarrow (\forall B \in \operatorname{Finset}\left(V\right),\; (B \in C) \Rightarrow ((A \neq B) \Rightarrow (\forall x \in V,\; (x \in \operatorname{inter}\left(A, B\right)) \Rightarrow (\exists F \in \operatorname{Finset}\left(V\right),\; (F \in C) \land (F \subseteq \operatorname{erase}\left(A \cup B, x\right))))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.IsCompatible` (`✓ std3`).

*Citation.* Aida Abiad and Sina Ghasemi Nezhad (2026). *Fort Abundance in Zero Forcing*. URL: <https://arxiv.org/abs/2609.11754v1>.

*Commentary.*

For a subcollection of the forts, nonemptiness and the displayed elimination condition give the paper’s definition.

**Definition 1.4 (Number of compatible collections).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{compatibleCount}\left(G\right) = \operatorname{card}\left(\operatorname{filter}\left(IsCompatible, \operatorname{powerset}\left(\operatorname{forts}\left(G\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.compatibleCount` (`✓ std3`).

*Citation.* Aida Abiad and Sina Ghasemi Nezhad (2026). *Fort Abundance in Zero Forcing*. URL: <https://arxiv.org/abs/2609.11754v1>.

*Commentary.*

Taking the powerset of the fort family restricts each member to a fort. The filter then retains exactly the source-compatible collections.

**Theorem 1.5 (Connected component product).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(\operatorname{ConnectedComponent}\left(G\right)\right)], [\forall (c : \operatorname{ConnectedComponent}\left(G\right)), \operatorname{Fintype}\left(c\right)], \operatorname{card}\left(\operatorname{emptyOrForts}\left(G\right)\right) = \prod_{c : \operatorname{ConnectedComponent}\left(G\right)} \operatorname{card}\left(\operatorname{emptyOrForts}\left(\operatorname{toSimpleGraph}\left(c\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.card_emptyOrForts_eq_prod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aida Abiad and Sina Ghasemi Nezhad (2026). *Fort Abundance in Zero Forcing*. URL: <https://arxiv.org/abs/2609.11754v1>.

*Commentary.*

Each neighbor of a vertex lies in its own component, so restriction preserves its selected-neighbor count. Restriction and union give inverse maps on the empty-or-fort families. For the empty graph the product is one.

**Theorem 1.6 (Universal seventh-power bound).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; 2^{\operatorname{card}\left(V\right)} \le \operatorname{card}\left(\operatorname{emptyOrForts}\left(G\right)\right)^{7}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.two_pow_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aida Abiad and Sina Ghasemi Nezhad (2026). *Fort Abundance in Zero Forcing*. URL: <https://arxiv.org/abs/2609.11754v1>.

*Commentary.*

On a connected graph of order at least three, take a largest independent set in the degree-at-least-two vertices, then a largest independent set in the remainder. The first allows arbitrary omissions. Outside the leaves and both independent sets, each vertex has two distinct neighbors inside, so any subset of those outside vertices can be added. Reserve one leaf per support vertex and extend subsets of the other leaves by choosing the reserved leaf exactly when its support sees an odd number of selected leaves. The three injections with multiplicities four, two and one give the bound. Connected cases of order at most two use the empty and full sets. The component product extends the inequality to every finite simple graph.

**Theorem 1.7 (Uniform polynomial growth).**

$$\forall I \in Type,\; \forall W \in (I \to Type),\; [\forall (i : I), \operatorname{Fintype}\left(W\left(i\right)\right)], \forall G \in (\forall (i : I), \operatorname{SimpleGraph}\left(W\left(i\right)\right)),\; (\exists C \in \mathbb{N},\; \exists d \in \mathbb{N},\; \forall i \in I,\; \operatorname{compatibleCount}\left(G\left(i\right)\right) \le C \cdot (\operatorname{card}\left(W\left(i\right)\right) + 1)^{d}) \Leftrightarrow (\exists N \in \mathbb{N},\; \forall i \in I,\; \operatorname{card}\left(W\left(i\right)\right) \le N)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.result` (`✓ std3`). ∎

*Resolves.* `Problems/abiad-ghasemi-nezhad-2026-compatible-fort-collections` (proved) by `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"abiad-ghasemi-nezhad-2026-compatible-fort-collections","declaration_gid":"D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Aida Abiad and Sina Ghasemi Nezhad (2026). *Fort Abundance in Zero Forcing*. URL: <https://arxiv.org/abs/2609.11754v1>.

*Commentary.*

Every singleton fort collection is compatible. For any polynomial of degree at most d, choose a natural C above the sum of the absolute coefficients. Its values at natural orders n are at most C times (n + 1) to the power d, which is itself a polynomial. The seventh power of this bound after adding one is eventually smaller than two to the power n. For orders bounded by N, counting all nonempty subcollections supplies the uniform constant 2^(2^N − 1) − 1. The classification concerns arbitrary forts. The Hicks et al. question concerns minimal forts.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.IsCompatible`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.card_emptyOrForts_eq_prod`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.compatibleCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.emptyOrForts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.forts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/CompatibleCollections.two_pow_card_le`
- Dependency: [D5/S3/Combinatorics/GeneralizedPetersen/ZeroForcingThreeFinite](../../GeneralizedPetersen/ZeroForcingThreeFinite.md)
