# The four-way weighted gluing characterization

## Abstract

The four-way weighted gluing characterization

K is an arbitrary additive commutative monoid. Var is an arbitrary attribute type and Value assigns an arbitrary type to each attribute. An assignment on X gives a value only at attributes in X. Table(X) is the finitely supported function from these original dependent assignments to K. For an inclusion h:X into Y, mu(h,R) is Finsupp.mapDomain of the original restriction map. All equalities are equalities of complete tables. No attribute-domain inhabitant or finite domain is assumed. The full four-way theorem quantifies over attributes and dependent domains in Type 0; the standalone overlap and running-intersection constructions are universe-polymorphic.

**Theorem 1.1 (The independent tagged path converse).**

$$\forall hc \in Conical\left(K\right),\; \forall hp \in PathGluing\left(K\right),\; Transportation\left(K\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/WeightedGluingCharacterization.path_transportation` (`✓ std3`). ∎

*Citation.* Albert Atserias and Phokion G. Kolaitis (2023). *Consistency of Relations over Monoids*. DOI: [10.48550/arXiv.2312.02023](https://doi.org/10.48550/arXiv.2312.02023). URL: <https://arxiv.org/abs/2312.02023v1>.

*Commentary.*

For every conical K, the path property quantifies over every dependent domain family on four distinct attributes A, B, C, D and every family of three finitely supported tables on AB, BC and CD. If every pair has a joint, it supplies one joint preserving all three. This implies that for all natural m and n, including zero, and all vectors b:Fin m to K and c:Fin n to K with equal totals, one matrix d has exactly those row and column sums. Put L=Fin m plus Fin n; A and D have domain L, while B and C have domain Bool. The AB relation uses (inl i,false) with b(i) and (inr j,true) with c(j); BC has the two diagonal tuples with the common total; CD uses (true,inl i) with b(i) and (false,inr j) with c(j). Explicit ABC and BCD joints and a crossed ABCD joint establish the three pairwise extensions without transportation. In the common joint Y, conicality eliminates forbidden projected fibers. The entries Y(inl i,false,false,inr j) have rows b and columns c, from that same Y. Zero vector coordinates, zero total and empty matrix dimensions are retained. The paper states transportation for positive dimensions; this construction also proves the zero-dimension cases.

**Theorem 1.2 (Four equivalent global properties).**

$$\forall K \in Type,\; AddCommMonoid\left(K\right) \Rightarrow \left(Conical\left(K\right) \Rightarrow \left(\left(Transportation\left(K\right) \Leftrightarrow OverlapGluing\left(K\right)\right) \land \left(\left(OverlapGluing\left(K\right) \Leftrightarrow RunningIntersectionGluing\left(K\right)\right) \land \left(RunningIntersectionGluing\left(K\right) \Leftrightarrow PathGluing\left(K\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/WeightedGluingCharacterization.weighted_gluing_four_way` (`✓ std3`). ∎

*Citation.* Albert Atserias and Phokion G. Kolaitis (2023). *Consistency of Relations over Monoids*. DOI: [10.48550/arXiv.2312.02023](https://doi.org/10.48550/arXiv.2312.02023). URL: <https://arxiv.org/abs/2312.02023v1>.

*Commentary.*

For every additive commutative monoid K with conicality, the theorem gives Transportation(K) if and only if OverlapGluing(K), OverlapGluing(K) if and only if RunningIntersectionGluing(K), and RunningIntersectionGluing(K) if and only if PathGluing(K). Transportation quantifies over all natural finite dimensions, including zero, and every balanced pair of vectors with zero coordinates allowed. Within the full four-way theorem, OverlapGluing quantifies over all Type-0 attribute types and dependent domains, arbitrary scopes and finitely supported tables, with equality of full overlap marginals. RunningIntersectionGluing quantifies over every finite ordered family satisfying the list property and every pairwise jointly extendible family of tables, concluding existence of one joint with all local marginals. PathGluing is the literal AB, BC, CD path on four distinct attributes, with arbitrary dependent domains and pairwise joint existence. Transportation gives binary refinement, the original finite-fiber construction gives overlap gluing, finite induction gives the global property, and the independent tagged converse closes the cycle. Empty supports, domains, scopes and families are included. K need not be nontrivial, and the scopes need not be finite. This formalizes the four-way characterization of the cited Theorem 3 and proves extensions to arbitrary scopes, the trivial monoid and zero matrix dimensions. The paper assumes finite scopes and nontrivial positive commutative monoids, and states transportation for positive dimensions. No uniqueness or normalized-probability assumption is imposed.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Gluing/WeightedGluingCharacterization.path_transportation`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/WeightedGluingCharacterization.weighted_gluing_four_way`
- Dependency: [D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection](WeightedRunningIntersection.md)
