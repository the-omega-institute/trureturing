# Removing faces from a connected surface

## Abstract

On a connected surface the curls at all removed faces but one are free coordinates of the edge functions closed at the other faces.

A surface is given by a finite set of edges and, for each edge, a left face and a right face. Equality of edges and equality of faces can be tested. The curl of an edge function c at a face f is the sum of c over the edges with left face f minus the sum over the edges with right face f. The values lie in a commutative group whose equality is a relation.

The surface is connected: a finite chain of shared edges joins any two faces. The removed faces are those for which a Boolean test S is true.

**Theorem 1.1 (All removed faces but one give free coordinates).**

$${(\forall S, g, \operatorname{S}\left(g\right) \Rightarrow \operatorname{isomorphism}\left(curl, \operatorname{quotient}\left(\operatorname{closedOff}\left(S\right), closed\right), \operatorname{functions}\left(\operatorname{without}\left(S, g\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/ConnectedFaceRemoval.curl_coordinates_on_removed_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

closedOff(S) consists of the edge functions whose curl vanishes at every face that is not removed, and closed of those whose curl vanishes everywhere. The target consists of all functions, with values in the coefficient group, on the removed faces different from g. The map reads the curl at these faces. The theorem also states that the quotient is a commutative group, and it names the inverse map.

At least one face is removed. When g is the only removed face the target has one element, so removing a single face adds nothing.

This is Omega.Multigraph.removed_faces_equiv_of_connected with closedOffModClosed_laws.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/ConnectedFaceRemoval.curl_coordinates_on_removed_faces`
