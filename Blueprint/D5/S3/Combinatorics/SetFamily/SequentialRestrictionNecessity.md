# The operational characterization of finite connected covers

## Abstract

Universal sequential preservation is characterized by finite connected intersection covers.

**Definition 1.1 (The universal bounded contract).**

$$\forall V: Type, \forall H: \operatorname{Set}\left(\operatorname{Set}\left(V\right)\right), \operatorname{UniversalSequentialPreservation}\left(H\right) \iff {\forall R: \operatorname{RestrictionSystem}\left(V\right), \forall n: \mathbb{N}, \forall X: \mathbb{N} \Rightarrow \operatorname{Set}\left(V\right), \forall r: \forall i < n, \operatorname{Data}\left(R, \operatorname{X}\left(i\right)\right), {\forall i: \mathbb{N}, {i < n} \Rightarrow \operatorname{X}\left(i\right) \in H} \Rightarrow {\forall i: \mathbb{N}, {i < n} \Rightarrow \forall k: \mathbb{N}, {{k < n} \land {i < k}} \Rightarrow \operatorname{rho}\left(\operatorname{Intersection}\left(\operatorname{X}\left(i\right), \operatorname{X}\left(k\right)\right), \operatorname{X}\left(i\right), \operatorname{r}\left(i\right)\right) = \operatorname{rho}\left(\operatorname{Intersection}\left(\operatorname{X}\left(i\right), \operatorname{X}\left(k\right)\right), \operatorname{X}\left(k\right), \operatorname{r}\left(k\right)\right)} \Rightarrow {\forall t: \mathbb{N}, {{1 \leq t} \land {t < n}} \Rightarrow \operatorname{Intersection}\left(\operatorname{X}\left(t\right), \operatorname{U}\left(t\right)\right) \neq \emptyset} \Rightarrow {\forall j: \mathbb{N}, {{1 \leq j} \land {j \leq n}} \Rightarrow \forall i: \mathbb{N}, {i < j} \Rightarrow \operatorname{rho}\left(\operatorname{X}\left(i\right), \operatorname{U}\left(j\right), \operatorname{e}\left(j\right)\right) = \operatorname{r}\left(i\right)} \land {\forall j: \mathbb{N}, {{1 \leq j} \land {j < n}} \Rightarrow \operatorname{rho}\left(\operatorname{Intersection}\left(\operatorname{U}\left(j\right), \operatorname{X}\left(j\right)\right), \operatorname{U}\left(j\right), \operatorname{e}\left(j\right)\right) = \operatorname{rho}\left(\operatorname{Intersection}\left(\operatorname{U}\left(j\right), \operatorname{X}\left(j\right)\right), \operatorname{X}\left(j\right), \operatorname{r}\left(j\right)\right)}}$$

*Formalization.* `D5/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity.UniversalSequentialPreservation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scope type V and the data universe are independent and arbitrary. R ranges over every RestrictionSystem on V: data on every subset, coherent restriction maps, and a total merge with both marginal laws whenever the entire overlap agrees. For every natural n, X is a scope sequence and r(i) is supplied only for i<n. All X(i) with i<n belong to H, every i<k<n agrees on the complete intersection, and every 1<=t<n has a nonempty attachment to its accumulated prefix.

In the formula U(j)=prefixUnion(X,j) and e(j)=evaluate(R,X,r,j) are the existing bounded definitions. Thus U(0)=empty, U(1)=X(0), and U(j+2)=U(j+1) union X(j+1); e(1)=r(0), and positive successors use the actual supplied merge. rho(A,B,x) restricts x from B to A. Every 1<=j<=n preserves every occurrence i<j, and every 1<=j<n agrees with r(j) on U(j) intersection X(j). The n=0 ranges are empty. No state outside the bounded input is selected.

**Theorem 1.2 (Necessary and sufficient geometry).**

$$\forall V: Type, \forall H: \operatorname{Set}\left(\operatorname{Set}\left(V\right)\right), \operatorname{UniversalSequentialPreservation}\left(H\right) \iff \operatorname{FiniteConnectedCoverProperty}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity.universalSequentialPreservation_iff_finiteConnectedCover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

FiniteConnectedCoverProperty means that for every finite nonempty subfamily S of H whose own intersection graph is connected, and every C in H, some B in S contains C intersection union(S). The graph has an edge exactly between distinct scopes with nonempty intersection. V, H, and their scopes may be empty or infinite; the sequences and tested subfamilies are finite.

For sufficiency, no_weakGammaCycle_iff_finiteConnectedCover supplies absence of a weak gamma-cycle. sequential_preservation then supplies precisely the two conclusion ranges. Its attachment premise only asks for t+1<n; the universal contract supplies each of these from its premise t<n.

For necessity, a weak gamma-cycle has k>=3 original scopes Y(i) and cyclic intersection points a(i). The two exclusions say that alpha=a(0) occurs only on Y(0),Y(1), and beta=a(1) only on Y(1),Y(2). A scope A is observed by the subset of Fin(2) whose coordinates map to alpha or beta inside A. Its data are all Boolean relations on assignments to that trace, lifted with ULift into the independently specified data universe. Empty relations remain valid data, and the empty trace has two relation states.

Restrictions are direct images under Set.domRestrict₂. The total merge directly uses NaturalJoin.naturalJoin with the explicit constant Bool value family. NaturalJoin.naturalJoin_greatest supplies the two automatic marginal inclusions. Equality of overlap projections supplies a matching tuple for each given input tuple. Set.iUnionLift and Set.iUnionLift_mk glue those compatible assignments and recover both restrictions, proving both marginal equalities on every scope pair and every compatible input pair. Identity and composition hold for all restriction maps. These laws include empty scopes, overlaps and relations.

Use the original order Y(2),...,Y(k-1),Y(0),Y(1). Each attachment is witnessed already in its preceding scope by the cyclic point; this includes k=3. Every earlier input is the full relation, and the final input is the diagonal of constant assignments. Each earlier trace is a subsingleton, so projecting the diagonal to every earlier overlap gives the full relation there. This proves all pairwise input equalities on the actual complete intersections.

Induction on the actual evaluate definition makes every prefix before the final input full. At prefix count j=k-1, alpha occurs through Y(0) and beta through Y(2), and both also lie in the next scope Y(1). Hence the full prefix restricts to all Boolean assignments on the final overlap, while the last input restricts to the diagonal. The assignment 01 separates them. This contradicts the required Q equality at j=k-1 and proves necessity. The diagonal is a joint for the selected input relations; the obstruction concerns the demanded intermediate complete-overlap equality, not existence of a joint.

Albert Atserias and Phokion G. Kolaitis, Gamma Acyclicity, Annotated Relations, and Consistency Witness Functions, ICDT 2026, Theorems 14 and 15 and Corollary 16, DOI 10.4230/LIPIcs.ICDT.2026.16, CC BY 4.0, supply the finite annotated necessity and characterization as prior work. The present theorem is the arbitrary-scope universal restriction-system formulation. It adds no finiteness, nonemptiness, terminal empty fiber, unique merge or algebraic operation hypothesis. It supplies no weighted-relation, quantum, semijoin formula or physical-realization claim.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity.UniversalSequentialPreservation`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity.universalSequentialPreservation_iff_finiteConnectedCover`
- Dependency: [D5/S3/Combinatorics/SetFamily/SequentialRestriction](SequentialRestriction.md)
- Dependency: [D5/S3/ConceptDynamics/SpacetimeWorld/NaturalJoin](../../ConceptDynamics/SpacetimeWorld/NaturalJoin.md)
