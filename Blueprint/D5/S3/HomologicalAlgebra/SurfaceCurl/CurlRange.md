# The range of the curl and removed faces

## Abstract

The range of the curl on a surface, all additive relations between the face equations, and the effect of removing any set of faces.

A surface is given by a finite set of edges and, for each edge, a left face and a right face. Equality of edges and equality of faces can be tested. The curl of an edge function c at a face f is the sum of c over the edges with left face f minus the sum over the edges with right face f. The values lie in a commutative group whose equality is a relation. An equivalence sign below stands for this relation.

Two faces are linked when a finite chain of shared edges joins them. A linked class is the set of all faces linked to a given one, and classSum(f, v) is the sum of the face function v over the class of f. The number of faces is finite.

**Theorem 1.1 (A face function is a curl exactly when it sums to zero over every linked class).**

$${(\forall v, {(\exists c, {(\forall f, \operatorname{curl}\left(c, f\right) \equiv \operatorname{v}\left(f\right))})} \Leftrightarrow {(\forall f, \operatorname{classSum}\left(f, v\right) \equiv 0)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/CurlRange.curl_range_iff_class_sums_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The condition is necessary because every edge is added once and subtracted once within one class. A tree of shared edges in each class shows that it is sufficient.

This is Omega.Multigraph.mem_range_curl_iff.

**Theorem 1.2 (An additive relation holds for all curls exactly when it is constant on linked classes).**

$${(\forall a, {(\forall f, \operatorname{homomorphism}\left(\operatorname{a}\left(f\right)\right))} \Rightarrow \left({(\forall c, \operatorname{sum}\left(f, \operatorname{apply}\left(\operatorname{a}\left(f\right), \operatorname{curl}\left(c, f\right)\right)\right) \equiv 0)} \Leftrightarrow {(\forall f, g, \operatorname{linked}\left(f, g\right) \Rightarrow {(\forall y, \operatorname{apply}\left(\operatorname{a}\left(f\right), y\right) \equiv \operatorname{apply}\left(\operatorname{a}\left(g\right), y\right))})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/CurlRange.annihilates_curls_iff_constant_on_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every face f, a(f) is a homomorphism from the coefficients into one commutative group. The sum on the left runs over all faces f. The face equations therefore have one independent relation for each linked class and no others.

This is Omega.Multigraph.curl_relation_iff.

**Theorem 1.3 (The curl classifies the edge functions that removed faces add).**

$${(\forall S, \operatorname{isomorphism}\left(curl, \operatorname{quotient}\left(\operatorname{closedOff}\left(S\right), closed\right), \operatorname{balanced}\left(S\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/CurlRange.curl_classifies_removed_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

S is any set of faces, with or without a membership test. closedOff(S) consists of the edge functions whose curl vanishes at every face outside S, and closed of those whose curl vanishes everywhere. balanced(S) consists of the face functions that vanish outside S and sum to zero over every linked class. The theorem also states that both sides are commutative groups, and it names the inverse map.

The surface need not be connected.

This is Omega.Multigraph.removed_faces_classification with closedOffModClosed_laws and balancedGroup_laws.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/CurlRange.annihilates_curls_iff_constant_on_classes`
- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/CurlRange.curl_classifies_removed_faces`
- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/CurlRange.curl_range_iff_class_sums_zero`
