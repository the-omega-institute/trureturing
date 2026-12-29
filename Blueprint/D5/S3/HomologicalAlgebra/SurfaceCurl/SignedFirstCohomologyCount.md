# Counting first cohomology of a signed surface

## Abstract

The number of elements of first cohomology of a signed surface with removed faces, as a criterion for gradients to be curl-free.

Each of finitely many edges has a left face, a right face and a sign. Equality of edges and equality of faces can be tested. The signed curl of an edge function at a face adds its values on the edges with this left face and subtracts the values, multiplied by their signs, on the edges with this right face. The values lie in a commutative group whose equality is a relation.

Every edge also has a tail and a head among the vertices, and equality of vertices can be tested. The gradient of a vertex function is its value at the head minus its value at the tail. H1(S) consists of the edge functions whose signed curl vanishes at every face outside S, where two functions are equal when their difference is a gradient.

**Theorem 1.1 (Gradients are curl-free exactly when the cohomology has the expected number of elements).**

$${(\forall g, \operatorname{closedOff}\left(S, \operatorname{gradient}\left(g\right)\right))} \Leftrightarrow h \cdot n^{v + s} = n^{e + c + p} \cdot t^{m}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/SignedFirstCohomologyCount.gradients_curl_free_iff_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The letters count finite sets: n the coefficients, t the coefficients a with a + a = 0, e the edges, v the vertices, c the connected components of the graph of vertices and edges, s the faces outside S, p the orientable linked classes of faces without a face of S, m the linked classes without a face of S that are not orientable, and h the elements of H1(S). Each count is a hypothesis of the theorem, and the set of faces is finite.

The left side says that the signed curl of every gradient vanishes at every face outside S. The formula avoids division by moving the factors of the denominator to the left.

This is Omega.Multigraph.card_first_cohomology.

**Theorem 1.2 (The counts exist).**

$${(\forall S, \left(\left(\left({(\forall f, \left(\neg \operatorname{S}\left(f\right)\right) \lor \left(\neg \left(\neg \operatorname{S}\left(f\right)\right)\right))} \land \operatorname{finite}\left(coefficients\right)\right) \land \operatorname{finite}\left(vertices\right)\right) \land \operatorname{finite}\left(faces\right)\right) \Rightarrow {(\exists t, e, c, s, p, m, h, \operatorname{counts}\left(S, t, e, c, s, p, m, h\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/SurfaceCurl/SignedFirstCohomologyCount.counts_exist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every face it is known whether it lies outside S. The seven numbers are those of the first theorem, and counts says that each of them counts its set. The number of edges is finite by the definition of a surface.

This is Omega.Multigraph.exists_cohomology_counts.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/SignedFirstCohomologyCount.counts_exist`
- Truth anchor: `D5/S3/HomologicalAlgebra/SurfaceCurl/SignedFirstCohomologyCount.gradients_curl_free_iff_count`
