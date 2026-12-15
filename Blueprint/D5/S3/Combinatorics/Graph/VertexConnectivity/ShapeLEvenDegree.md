# Vertex connectivity in shape (L) at even degree

## Abstract

The minimum vertex connectivity is six at degrees d ≥ 12 with d ≡ 0 or 2 modulo six.

**Theorem 1.1 (The uniform lower bound of six).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.six_le_vertexConnectivity_of_even_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.six_le_vertexConnectivity_of_even_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Let d ≥ 12 be congruent to zero or two modulo six. Either residue makes d even. Every finite connected simple d-regular graph of shape (L) under the full automorphism group has vertex connectivity at least six.

`D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.six_le_vertexConnectivity_of_degree_twelve` supplies the base case. For d = 2s with s ≥ 7, suppose the connectivity κ is at most five and take a minimum-cut atom of size a. Let r be the crossing degree of an atom vertex and let t be the number of atom neighbors of a boundary vertex. Then ar = κt, 2s = kt with k ≥ 2, and a ≥ 2s + 1 − κ and a ≥ 2s + 1 − r. These imply r ≤ 2.

For r = 1, each atom vertex has a unique boundary label. Its odd internal degree 2s − 1 gives transitivity on directed internal edges. A vertex stabilizer acts transitively on its internal neighbors and fixes its own label. Since each label appears at most t ≤ s times, these neighbors lie in at least two and at most four equal nonempty fibers of other labels. Their number divides 2s − 1, so it equals three. This contradicts the residue of d modulo six.

For r = 2, the bounds force k = 2 and t = s. Summing intersections with a fixed vertex's pair of labels over all other atom vertices gives 2s − 2. The common intersection size on internal edges cannot be zero. Otherwise the 2s − 2 internal neighbors avoid the s vertices with one fixed label, although a ≤ 5s/2. The common size is therefore one and every distinct nonneighbor contributes zero. All atom vertices would have distinct label pairs, while the boundary supplies at most ten pairs and a ≥ 2s − 1.

**Theorem 1.2 (A graph attaining six at each degree).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.exists_even_degree_shapeL`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.exists_even_degree_shapeL` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

For every d ≥ 12 congruent to zero or two modulo six, a finite connected simple d-regular graph of shape (L) attains vertex connectivity six.

Put s = d/2. Take two copies of the categorical product of a triangle and an s-vertex clique. Within each copy, join two vertices when both coordinates differ. Add six independent vertices indexed by a triangle coordinate and a bit. Each is adjacent to the entire fiber of its triangle coordinate in both copies. The degree at a product vertex is 2(s − 1) + 2, while each independent vertex has degree 2s.

An internal edge has s − 2 common neighbors, and a crossing edge has zero. The product vertices are exactly the vertices incident to edges with s − 2 common neighbors, so the full automorphism group preserves them. Permutations of the copies, triangle coordinates, clique coordinates and bit labels act transitively within each vertex part and each edge type. Deleting the six independent vertices separates the copies, and the universal lower bound gives equality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.six_le_vertexConnectivity_of_degree_twelve`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.exists_even_degree_shapeL`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.six_le_vertexConnectivity_of_even_degree`
- Dependency: [D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve](ShapeLDegreeTwelve.md)
