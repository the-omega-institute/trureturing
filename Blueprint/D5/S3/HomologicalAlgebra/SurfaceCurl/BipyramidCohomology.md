# Cohomology of a bipyramid

## Abstract

On a bipyramid with any finite rim, curl-free edge functions are gradients, and removed faces give free coordinates of cohomology.

The rim is a finite cycle of any positive length, and next(i) is the rim vertex after i. Equality of rim vertices can be tested, which gives a test for equality of faces. There are two poles, named by the Boolean values. The edge rim(i) runs from i to next(i), and the edge spoke(b, i) runs from the pole b to i. The face (b, i) is spanned by the pole b and the edge rim(i). The curl of an edge function adds its values on the edges with a given left face and subtracts those with this right face. The gradient of a vertex function is its value at the head of an edge minus its value at the tail.

The values lie in a commutative group whose equality is a relation, written as an equivalence sign below.

**Theorem 1.1 (The curl at the two kinds of faces).**

$${(\forall c, i, \operatorname{curl}\left(c, false, i\right) \equiv \operatorname{c}\left(\operatorname{rim}\left(i\right)\right) + \operatorname{c}\left(\operatorname{spoke}\left(false, i\right)\right) - \operatorname{c}\left(\operatorname{spoke}\left(false, \operatorname{next}\left(i\right)\right)\right) \land \operatorname{curl}\left(c, true, i\right) \equiv \operatorname{c}\left(\operatorname{spoke}\left(true, \operatorname{next}\left(i\right)\right)\right) - \operatorname{c}\left(\operatorname{rim}\left(i\right)\right) - \operatorname{c}\left(\operatorname{spoke}\left(true, i\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology.curl_at_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The faces at the two poles have opposite orientations along the rim, so the value on a rim edge occurs with both signs.

This is Omega.Multigraph.bipyramid_curl_false and bipyramid_curl_true.

**Theorem 1.2 (Kernels and ranges of the gradient and the curl).**

$$\left({(\forall g, {(\forall e, \operatorname{gradient}\left(g, e\right) \equiv 0)} \Leftrightarrow {(\exists a, {(\forall v, \operatorname{g}\left(v\right) \equiv a)})})} \land {(\forall c, {(\forall f, \operatorname{curl}\left(c, f\right) \equiv 0)} \Leftrightarrow {(\exists g, {(\forall e, \operatorname{c}\left(e\right) \equiv \operatorname{gradient}\left(g, e\right))})})}\right) \land {(\forall w, {(\exists c, {(\forall f, \operatorname{curl}\left(c, f\right) \equiv \operatorname{w}\left(f\right))})} \Leftrightarrow \operatorname{sum}\left(w\right) \equiv 0)}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology.kernels_and_ranges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here e runs over the edges, v over the vertices, f over the faces, and sum(w) is the sum of the face function w over all faces. The three parts say which vertex functions have gradient zero, which edge functions have curl zero, and which face functions are curls.

This is Omega.Multigraph.bipyramid_exact.

**Theorem 1.3 (Cohomology of the bipyramid with removed faces).**

$${(\forall S, g, \operatorname{S}\left(g\right) \Rightarrow \operatorname{isomorphism}\left(curl, \operatorname{quotient}\left(\operatorname{closedOff}\left(S\right), gradients\right), \operatorname{functions}\left(\operatorname{without}\left(S, g\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology.cohomology_with_removed_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A Boolean test S selects the removed faces, and g is one of them. closedOff(S) consists of the edge functions whose curl vanishes at every face that is not removed. The target consists of all functions, with values in the coefficient group, on the removed faces different from g. The map reads the curl at these faces. The theorem also states that the quotient is a commutative group, and it names the inverse map.

This is Omega.Multigraph.bipyramid_removed_faces with bipyramid_closedOffModGradients_laws.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology.cohomology_with_removed_faces`
- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology.curl_at_faces`
- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology.kernels_and_ranges`
