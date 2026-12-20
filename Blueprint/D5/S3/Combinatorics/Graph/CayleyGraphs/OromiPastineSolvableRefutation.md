# A solvable Cayley graph with noncommuting distance matrices

## Abstract

A connected Cayley graph on 96 vertices over the solvable group S₄ × C₄ is 1-CDDR and fails CDDR.

**Definition 1.1 (The source's Cayley graph).**

$$\forall G \in \mathrm{Type},\; [\operatorname{Group}\left(G\right)], \forall S \in \operatorname{Set}\left(G\right),\; \forall x \in G,\; \forall y \in G,\; (\operatorname{Adj}\left(\operatorname{cayley}\left(S\right), x, y\right)) \Leftrightarrow ((x \ne y) \land ((x \cdot y^{-1} \in S) \lor (y \cdot x^{-1} \in S)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.cayley` (`✓ std3`).

*Citation.* Agustín Oromí and Adrián Pastine (2026). *Commutative Distance-Regularity: Algebraic Hierarchies and Cayley Graph Constructions*. DOI: [10.48550/arXiv.2606.14538](https://doi.org/10.48550/arXiv.2606.14538). URL: <https://arxiv.org/html/2606.14538v1>.

*Commentary.*

For a group G and subset S, pull the Mathlib Cayley graph back along inversion. For an inverse-closed set excluding the identity, this gives exactly the adjacency yx⁻¹ ∈ S from §1 of arXiv:2606.14538v1.

**Definition 1.2 (Exact-distance matrices).**

$$\forall V \in \mathrm{Type},\; \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall i \in \mathrm{Nat},\; \forall x \in V,\; \forall y \in V,\; \operatorname{D}\left(H, i, x, y\right) = \operatorname{if}\left(\operatorname{dist}\left(H, x, y\right) = i, 1, 0\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.distanceMatrix` (`✓ std3`).

*Citation.* Agustín Oromí and Adrián Pastine (2026). *Commutative Distance-Regularity: Algebraic Hierarchies and Cayley Graph Constructions*. DOI: [10.48550/arXiv.2606.14538](https://doi.org/10.48550/arXiv.2606.14538). URL: <https://arxiv.org/html/2606.14538v1>.

*Commentary.*

For each natural index i and simple graph H on a vertex type V, Dᵢ(H) is the integer matrix indexed by V with the indicated zero-one entries. The distance is Mathlib's shortest-walk distance. On a connected graph, a product entry counts vertices at the two prescribed distances.

**Definition 1.3 (The solvable-group conjecture).**

$$(claim) \Leftrightarrow (\forall G \in \mathrm{Type},\; [\operatorname{Group}\left(G\right)], [\operatorname{Fintype}\left(G\right)], \forall S \in \operatorname{Set}\left(G\right),\; (\operatorname{IsSolvable}\left(G\right)) \Rightarrow ((\neg (1 \in S)) \Rightarrow ((\forall t \in G,\; (t \in S) \Rightarrow (t^{-1} \in S)) \Rightarrow ((\operatorname{closure}\left(S\right) = G) \Rightarrow ((\forall i \in \mathrm{Nat},\; \operatorname{D}\left(\operatorname{cayley}\left(S\right), 1\right) \cdot \operatorname{D}\left(\operatorname{cayley}\left(S\right), i\right) = \operatorname{D}\left(\operatorname{cayley}\left(S\right), i\right) \cdot \operatorname{D}\left(\operatorname{cayley}\left(S\right), 1\right)) \Rightarrow (\forall i \in \mathrm{Nat},\; \forall j \in \mathrm{Nat},\; \operatorname{D}\left(\operatorname{cayley}\left(S\right), i\right) \cdot \operatorname{D}\left(\operatorname{cayley}\left(S\right), j\right) = \operatorname{D}\left(\operatorname{cayley}\left(S\right), j\right) \cdot \operatorname{D}\left(\operatorname{cayley}\left(S\right), i\right)))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.claim` (`✓ std3`).

*Citation.* Agustín Oromí and Adrián Pastine (2026). *Commutative Distance-Regularity: Algebraic Hierarchies and Cayley Graph Constructions*. DOI: [10.48550/arXiv.2606.14538](https://doi.org/10.48550/arXiv.2606.14538). URL: <https://arxiv.org/html/2606.14538v1>.

*Commentary.*

Section 9 asks whether 1-CDDR implies CDDR for every Cayley graph on a finite solvable group. The closure condition means S generates G. Inverse closure and exclusion of the identity give the simple undirected Cayley graph of the paper. The paper's intersection-size formulation uses positive indices up to the diameter. The equivalent matrix formulation in Definition 7.1 includes index zero, and Section 2 includes the identity matrix A₀ in the CDDR family. Lean quantifies over all natural indices, with zero matrices above the diameter of the connected Cayley graph. [Definition 7.1](https://arxiv.org/html/2606.14538v1#S7.Thmtheorem1.p2.1) · [Section 2](https://arxiv.org/html/2606.14538v1#S2.p4.1)

**Theorem 1.4 (The 96-vertex counterexample).**

$$\neg (\forall G \in \mathrm{Type},\; [\operatorname{Group}\left(G\right)], [\operatorname{Fintype}\left(G\right)], \forall S \in \operatorname{Set}\left(G\right),\; (\operatorname{IsSolvable}\left(G\right)) \Rightarrow ((\neg (1 \in S)) \Rightarrow ((\forall t \in G,\; (t \in S) \Rightarrow (t^{-1} \in S)) \Rightarrow ((\operatorname{closure}\left(S\right) = G) \Rightarrow ((\forall i \in \mathrm{Nat},\; \operatorname{D}\left(\operatorname{cayley}\left(S\right), 1\right) \cdot \operatorname{D}\left(\operatorname{cayley}\left(S\right), i\right) = \operatorname{D}\left(\operatorname{cayley}\left(S\right), i\right) \cdot \operatorname{D}\left(\operatorname{cayley}\left(S\right), 1\right)) \Rightarrow (\forall i \in \mathrm{Nat},\; \forall j \in \mathrm{Nat},\; \operatorname{D}\left(\operatorname{cayley}\left(S\right), i\right) \cdot \operatorname{D}\left(\operatorname{cayley}\left(S\right), j\right) = \operatorname{D}\left(\operatorname{cayley}\left(S\right), j\right) \cdot \operatorname{D}\left(\operatorname{cayley}\left(S\right), i\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/oromi-pastine-2026-solvable-cddr` (refuted) by `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oromi-pastine-2026-solvable-cddr","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Agustín Oromí and Adrián Pastine (2026). *Commutative Distance-Regularity: Algebraic Hierarchies and Cayley Graph Constructions*. DOI: [10.48550/arXiv.2606.14538](https://doi.org/10.48550/arXiv.2606.14538). URL: <https://arxiv.org/html/2606.14538v1>.

*Commentary.*

Use the group of permutations of four letters times the additive group of ZMod 4. The generators at cyclic coordinate 2 have image strings 0213, 1230, 2310, 3012, 3120 and 3201. The remaining generators are 1032 at coordinates 1 and 3 and 3210 at coordinates 0, 1 and 3. Mathlib gives solvability of the permutation factor and the cyclic factor is abelian. The distance certificate checks the label at the identity, the bound across edges, and a descending step at every positive label. It yields connectedness and exact graph distances, with equal shell sizes from every vertex. Reindexing the matrix product at (x,z) by t = xy⁻¹ replaces its intermediate vertex y by a first group factor t. Its second factor is t⁻¹xz⁻¹. The kernel checks both orders involving the adjacency matrix at every endpoint difference and every radius up to four. At g = (0231, 2), the (1, g⁻¹) entries of D₂D₃ and D₃D₂ are 13 and 14 respectively.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.cayley`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.distanceMatrix`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.result`
