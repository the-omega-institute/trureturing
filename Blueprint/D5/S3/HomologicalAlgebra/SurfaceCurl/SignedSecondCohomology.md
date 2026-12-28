# Second cohomology of a signed surface

## Abstract

Second cohomology of a signed surface with removed faces, by oriented sums and sums modulo doubles over the linked classes of faces.

Each of finitely many edges has a left face, a right face and a sign. Equality of edges and equality of faces can be tested. The signed curl of an edge function at a face adds its values on the edges with this left face and subtracts the values, multiplied by their signs, on the edges with this right face. The values lie in a commutative group whose equality is a relation.

A linked class of faces is orientable when signs on its faces exist that agree across every edge of the class up to the sign of the edge. H2(S) consists of the functions on all faces, where two functions are equal when their difference agrees with a signed curl at every face outside S. The group classValues(S) has one copy of the coefficients for each orientable class without faces of S and one copy modulo doubles for each class without faces of S that is not orientable.

**Theorem 1.1 (Sums over linked classes classify second cohomology).**

$${(\forall S, s, \left({(\forall q, \operatorname{meets}\left(S, q\right) \lor \operatorname{avoids}\left(S, q\right))} \land {(\forall q, \left(\operatorname{orientable}\left(q\right) \land \operatorname{avoids}\left(S, q\right)\right) \Rightarrow \operatorname{orients}\left(\operatorname{s}\left(q\right), q\right))}\right) \Rightarrow \operatorname{isomorphism}\left(\operatorname{totals}\left(s\right), \operatorname{H2}\left(S\right), \operatorname{classValues}\left(S\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/SignedSecondCohomology.class_sums_classify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

S is a set of faces such that every linked class contains a face of S or contains none. Every set given by a Boolean test has this property, by the second theorem. For every orientable class q without faces of S, s(q) is an orientation of q. The map totals(s) adds a face function over the classes, with the signs of s(q) on orientable classes and without signs on the others. The theorem also states that both sides are commutative groups, and it names the inverse map.

This is Omega.Multigraph.second_cohomology with secondCohomology_laws and classValues_laws.

**Theorem 1.2 (Second cohomology is computed on the remaining faces).**

$${(\forall S, {(\forall q, \operatorname{meets}\left(S, q\right) \lor \operatorname{avoids}\left(S, q\right))} \land \operatorname{isomorphism}\left(restriction, \operatorname{H2}\left(S\right), \operatorname{quotient}\left(\operatorname{functions}\left(\operatorname{outside}\left(S\right)\right), \operatorname{restricted}\left(curls\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/SignedSecondCohomology.restriction_to_remaining_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

S is given by a Boolean test. The target consists of the functions on the faces outside S modulo the restrictions of all signed curls to these faces. The theorem names the inverse map, which extends a function by zero.

This is Omega.Multigraph.meetsOrAvoids_of_test and Omega.Multigraph.secondCohomology_restrict_isIso.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/SignedSecondCohomology.class_sums_classify`
- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/SignedSecondCohomology.restriction_to_remaining_faces`
