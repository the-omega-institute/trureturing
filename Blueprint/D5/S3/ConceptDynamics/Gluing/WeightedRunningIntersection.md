# Weighted running-intersection gluing

## Abstract

Weighted running-intersection gluing

K is an arbitrary additive commutative monoid. Var is an arbitrary attribute type and Value assigns an arbitrary type to each attribute. An assignment on X gives a value only at attributes in X. Table(X) is the finitely supported function from these original dependent assignments to K. For an inclusion h:X into Y, mu(h,R) is Finsupp.mapDomain of the original restriction map. All equalities are equalities of complete tables. No attribute-domain inhabitant or finite domain is assumed. These standalone constructions are universe-polymorphic. The paper assumes finite scopes and nontrivial positive commutative monoids; these constructions prove extensions to arbitrary scopes and the trivial monoid. The full four-way characterization uses Type-0 attributes and dependent domains and includes transportation in all natural matrix dimensions, including zero, whereas the paper states transportation for positive dimensions.

**Theorem 1.1 (A singleton marginal).**

$$\forall h \in ScopeInclusion,\; \forall a \in Assignment,\; \forall c \in K,\; mu\left(h, single\left(a, c\right)\right) = single\left(restrict\left(h, a\right), c\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.marginal_single` (`✓ std3`). ∎

*Citation.* Albert Atserias and Phokion G. Kolaitis (2023). *Consistency of Relations over Monoids*. DOI: [10.48550/arXiv.2312.02023](https://doi.org/10.48550/arXiv.2312.02023). URL: <https://arxiv.org/abs/2312.02023v1>.

*Commentary.*

For every inclusion X into Y, assignment a on Y and coefficient c in K, the marginal of the singleton at a with coefficient c is the singleton at its restriction with the same coefficient. Zero coefficients and empty scopes are included.

**Theorem 1.2 (Identity restriction).**

$$\forall R \in Table\left(X\right),\; mu\left(identity, R\right) = R$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.marginal_refl` (`✓ std3`). ∎

*Citation.* Albert Atserias and Phokion G. Kolaitis (2023). *Consistency of Relations over Monoids*. DOI: [10.48550/arXiv.2312.02023](https://doi.org/10.48550/arXiv.2312.02023). URL: <https://arxiv.org/abs/2312.02023v1>.

*Commentary.*

For every scope X and every table R on X, restriction along the identity leaves R unchanged.

**Theorem 1.3 (Composition of complete marginals).**

$$\forall hXY \in XSubsetY,\; \forall hYZ \in YSubsetZ,\; \forall R \in Table\left(Z\right),\; mu\left(hXY, mu\left(hYZ, R\right)\right) = mu\left(compose\left(hXY, hYZ\right), R\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.marginal_comp` (`✓ std3`). ∎

*Citation.* Albert Atserias and Phokion G. Kolaitis (2023). *Consistency of Relations over Monoids*. DOI: [10.48550/arXiv.2312.02023](https://doi.org/10.48550/arXiv.2312.02023). URL: <https://arxiv.org/abs/2312.02023v1>.

*Commentary.*

For all scopes X contained in Y contained in Z, both successive complete marginals of every table on Z equal its direct marginal on X. This is the original Finsupp composition law applied to assignment restriction.

**Theorem 1.4 (A joint determines the overlap).**

$$\forall R \in Table\left(X\right),\; \forall S \in Table\left(Y\right),\; Joint\left(R, S\right) \Rightarrow muOverlap\left(R\right) = muOverlap\left(S\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.overlap` (`✓ std3`). ∎

*Citation.* Albert Atserias and Phokion G. Kolaitis (2023). *Consistency of Relations over Monoids*. DOI: [10.48550/arXiv.2312.02023](https://doi.org/10.48550/arXiv.2312.02023). URL: <https://arxiv.org/abs/2312.02023v1>.

*Commentary.*

For every pair of tables on X and Y, existence of a table on their union with those two marginals implies equality of their full marginals on X intersect Y. This implication needs only the additive commutative monoid laws. Pairwise joint existence is the premise; overlap equality is its consequence.

**Theorem 1.5 (Transportation constructs a joint).**

$$\forall hc \in Conical\left(K\right),\; \forall hr \in BinaryRefinement\left(K\right),\; OverlapGluing\left(K\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.overlap_gluing` (`✓ std3`). ∎

*Citation.* Albert Atserias and Phokion G. Kolaitis (2023). *Consistency of Relations over Monoids*. DOI: [10.48550/arXiv.2312.02023](https://doi.org/10.48550/arXiv.2312.02023). URL: <https://arxiv.org/abs/2312.02023v1>.

*Commentary.*

For every conical K with binary refinement, every attribute type Var, dependent domain family Value, scopes X and Y, and finitely supported tables R on X and S on Y, equality of their complete overlap marginals implies one table on X union Y with both exact marginals. Finite-fiber transportation is applied to the original support subtypes. The assignment union supplied by compatible_union_restrictions assembles the compatible cells, and the original matrix rows and columns give the two marginals. Empty supports and empty domains require no default value.

**Theorem 1.6 (One joint for the entire finite list).**

$$\forall hg \in OverlapGluing\left(K\right),\; RunningIntersectionGluing\left(K\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.running_intersection_gluing` (`✓ std3`). ∎

*Citation.* Albert Atserias and Phokion G. Kolaitis (2023). *Consistency of Relations over Monoids*. DOI: [10.48550/arXiv.2312.02023](https://doi.org/10.48550/arXiv.2312.02023). URL: <https://arxiv.org/abs/2312.02023v1>.

*Commentary.*

Assume overlap gluing for all attribute types, dependent domains and scopes over K. For every natural n, family S indexed by Fin n, and table R(i) on each S(i), suppose the family has the list running-intersection property and every pair R(i), R(j) has an actual joint on S(i) union S(j). Then one table on the union of all S(i) has marginal R(i) for every i. The list property says that each noninitial S(i) meets the union of earlier scopes inside one S(j) with j less than i. The induction uses that earlier pair joint to identify the exact separator marginals, glues the accumulated prefix table to R(i), and preserves all previous marginals by composition. An empty family uses zero; a nonempty family starts from its first table. Empty scopes retain arbitrary scalar mass. No scope finiteness or nontriviality of K is needed.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.marginal_comp`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.marginal_refl`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.marginal_single`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.overlap`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.overlap_gluing`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.running_intersection_gluing`
- Dependency: [D5/S3/ConceptDynamics/Observation/HistoryPayloadFactorization](../Observation/HistoryPayloadFactorization.md)
