# Perfect evolution algebras in supplied natural coordinates

## Abstract

Fixed-field matrix isomorphism and finite simple graph isomorphism.

The input matrix has its output coordinate in the row and its squared basis vector in the column. Coordinatewise multiplication followed by the matrix gives the bilinear product. Invertibility makes every vector a product with the all-ones vector.

**Theorem 1.1 (From structure matrices to finite simple graphs).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.matrix_isomorphic_iff_graph`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.matrix_isomorphic_iff_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For a fixed finite field, choose one generator of its unit group for all dimensions. Each point is a pair (i,a) of a basis index and a field unit. Arcs of the first color multiply the unit by the generator. Every relation isomorphism therefore maps (i,a) to (π(i),dᵢa). An arc of the second color from (i,a) to (j,b) requires b = Cⱼᵢ a². Unit targets exclude zero coefficients. Testing at a = 1 recovers the coefficient equation Cⱼᵢ dⱼ = dᵢ² Dπ(j),π(i), including zero entries. The monomial theorem identifies these solutions with all multiplication-preserving linear bijections. Each arc has a distinct pair of internal vertices. Their two leaf counts record the ordered endpoint roles and the color. Each original vertex has two leaves, so degree one identifies the attached leaves even in the presence of isolated vertices or relation loops. The trivial unit group is allowed.

**Theorem 1.2 (From finite simple graphs to structure matrices).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidence_isomorphic_iff_graph`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidence_isomorphic_iff_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Costoya, Ligouras, Tocino and Viruel, Definition 3.2 and Lemma 3.6 (arXiv:2002.03338v3), use one basis index per vertex and one per edge. The structure matrix has two identity blocks and the vertex-edge incidence block above the diagonal. Its determinant is one. The support of a vertex column consists of its diagonal entry. The support of an edge column also contains the two incident vertices. Permuting the support recovers adjacency, and a graph isomorphism permutes both index sets and preserves the matrix.

**Theorem 1.3 (Size of the finite simple graph).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.graph_vertex_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.graph_vertex_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

An arc is determined by its color, source index, target index and source unit. There are n times the number of units original points and at most twice n squared times the number of units arcs. The core has two vertices per arc. Each core vertex has at most six leaves. The resulting bound is linear in the number of matrix entries when the field is fixed. With u field units, the number of vertices is at most 35 u (n² + 1).

**Theorem 1.4 (Boolean adjacency matrix).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.graphAdjacency_correct`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.graphAdjacency_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The enumeration lists each vertex once. An accepted arc contributes two internal vertices. The vertices in the list are assigned consecutive indices, and the Boolean entry at two indices records adjacency of their listed vertices.

**Theorem 1.5 (Forward enumeration and output counts).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.forwardWork_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.forwardWork_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For n basis indices and u field units, p = n u. The enumeration considers p + 4 p squared core descriptions. The dense adjacency matrix writes one bit for every ordered pair of output vertices. Each candidate requires a bounded number of fixed-field table accesses and comparisons. After enumeration, each matrix cell uses the two stored vertex descriptions. The polynomial bounds these counts in the number of input coefficients by (u + 4u²)(n² + 1) + (35u(n² + 1))².

**Theorem 1.6 (Incidence matrix in edge enumeration order).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidenceArray_correct`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidenceArray_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For a graph on n consecutive indices, the edge list retains the adjacent pairs whose first index is smaller than the second. This lists each undirected edge exactly once. The dimension is n plus the edge count. Relabelling these indices identifies every entry with the incidence construction.

**Theorem 1.7 (Reverse enumeration and output counts).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidenceWork_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidenceWork_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The enumeration scans n squared pairs and stores at most n squared edges. Each output entry uses equality of indices and, in the incidence block, the two stored endpoints of its edge. The number of cells is bounded by (n + n squared) squared. The bounds count scans and cells for explicit dense inputs. A serialized machine-level time bound remains open.

**Theorem 1.8 (Isomorphism of the Boolean outputs).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.dense_graph_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.dense_graph_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A permutation of the dense Boolean adjacency matrices exists exactly when the input multiplication products are linearly isomorphic. Here the fixed generator and the unit-point enumerations are supplied.

**Theorem 1.9 (Isomorphism of the executable incidence outputs).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.dense_incidence_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.dense_incidence_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Both output matrices are invertible. Their multiplication products are linearly isomorphic exactly when the input simple graphs are isomorphic.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.dense_graph_reduction`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.dense_incidence_reduction`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.forwardWork_bound`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.graphAdjacency_correct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.graph_vertex_bound`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidenceArray_correct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidenceWork_bound`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.incidence_isomorphic_iff_graph`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.matrix_isomorphic_iff_graph`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/RationalHassePrinciple](RationalHassePrinciple.md)
