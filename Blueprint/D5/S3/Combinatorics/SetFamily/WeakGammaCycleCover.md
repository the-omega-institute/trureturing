# Weak gamma cycles and finite connected covers

## Abstract

Weak gamma cycles characterize single-scope covers of finite connected subfamilies.

**Definition 1.1 (The intersection graph).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.intersectionGraph`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.intersectionGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite family S of subsets of an arbitrary type V, the graph has the scopes A in S as vertices. Two vertices A and B are adjacent exactly when A and B are distinct and their intersection is nonempty. The graph uses the actual intersections of the scopes; it has no chosen or additional edges.

**Definition 1.2 (The weak gamma cycle).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.WeakGammaCycle`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.WeakGammaCycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A cycle in a family H consists of a natural length k at least three, scopes Y(0),...,Y(k-1) in H, and attributes a(0),...,a(k-1) in V. The scopes are pairwise distinct, and separately the attributes are pairwise distinct. For every i<k, a(i) belongs to both Y(i) and Y((i+1) mod k). The attribute a(0) is absent from every Y(j) with j<k other than Y(0) and Y(1). The attribute a(1) is absent from every Y(j) with j<k other than Y(1) and Y(2). There are no off-pair exclusions for later attributes.

The Lean sequences are functions on the natural numbers, with every condition restricted to indices below k. Values at later indices carry no condition. A finite indexed cyclic sequence extends to this representation by repeating modulo k; restriction to the first k entries recovers the ordinary cyclic sequence.

**Definition 1.3 (One member covers the external intersection).**

Lean statement: `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.FiniteConnectedCoverProperty`

*Formalization.* `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.FiniteConnectedCoverProperty` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every nonempty finite family S contained in H whose intersection graph is connected, and for every C in H, there is a B in S such that the intersection of C with the union of S is a subset of B. The scope C may itself belong to S. The carrier V, the whole family H, and every individual scope may be empty or infinite. Only S is required to be finite and nonempty.

**Theorem 1.4 (The exact equivalence).**

$$\forall V: Type, \forall H: \operatorname{Set}\left(\operatorname{Set}\left(V\right)\right), \neg{\operatorname{WeakGammaCycle}\left(H\right)} \Leftrightarrow \operatorname{FiniteConnectedCoverProperty}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.no_weakGammaCycle_iff_finiteConnectedCover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every type V and every set H of subsets of V, there is no finite weak gamma cycle in H if and only if H has the finite connected cover property. No assertion about all infinite connected subfamilies is included.

A cycle violates the cover property: remove Y(1), take C=Y(1), and order the remaining scopes as Y(2),...,Y(k-1),Y(0). The remaining family is connected. Both a(0) and a(1) belong to its union intersected with C, and the two exclusions ensure that no remaining scope contains both.

Conversely, suppose S and C violate the cover property. Choose X in S with inclusion-maximal intersection with C intersected with the union of S. Choose an attribute alpha in that intersection but outside X, and a shortest path from X to any scope containing alpha. Maximality supplies an attribute beta in X and C absent from the endpoint. Cut the path at its last scope containing beta. The endpoint, C, and the cut path form a cycle. Shortness prevents repeated edge attributes, and the first and last occurrence conditions give exactly the two exclusions.

The geometric argument follows Albert Atserias and Phokion G. Kolaitis, Gamma Acyclicity, Annotated Relations, and Consistency Witness Functions, ICDT 2026, Section 6 and Theorem 15, DOI 10.4230/LIPIcs.ICDT.2026.16. That paper is licensed CC BY 4.0. Its setting has a finite nonempty carrier and nonempty scopes. Here inclusion-maximality among finitely many intersections replaces cardinality maximization and the proof allows arbitrary carriers, families, and scopes.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.FiniteConnectedCoverProperty`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.WeakGammaCycle`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.intersectionGraph`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover.no_weakGammaCycle_iff_finiteConnectedCover`
