# Minimum vertex connectivity at degree thirteen

## Abstract

The minimum vertex connectivity of finite connected 13-regular simple graphs with at most two edge orbits is twelve.

Bašić and Potočnik ask for the minimum vertex connectivity at prime degrees at least thirteen congruent to one modulo six in arXiv:2612.18646v1, §6. At degree thirteen, their Corollary 6 gives a lower bound of eleven, and their 24-vertex lexicographic product K₆,₆[K₂] gives an upper bound of twelve. Their census statement concerns graphs on at most 48 vertices with exactly two edge orbits.

**Theorem 1.1 (Every qualifying graph has connectivity at least twelve).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.twelve_le_vertexConnectivity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.twelve_le_vertexConnectivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Suppose a finite connected 13-regular simple graph has at most two unordered edge orbits under its full automorphism group and connectivity at most eleven. The atoms cover the vertices by the prime-degree result. Write a for the size of an atom, m for the number of atoms in its boundary and κ for the connectivity. Boundary factorization gives κ = ma with m at least two. Counting neighbors of a vertex of the atom gives 13 ≤ a − 1 + κ. These inequalities force κ to be ten or eleven. Both factors are greater than one, which excludes the prime eleven.

At ten the inequalities force m = 2 and a = 5. Edges leaving atoms form a single orbit because an internal atom edge occupies the other orbit. An automorphism taking an edge from the atom to one boundary atom onto an edge from the atom to the other preserves the edge count between the two endpoint atoms, even if it exchanges their roles. The two boundary counts are therefore equal. The sum of degrees over the atom counts each internal edge twice and adds the two equal boundary counts, so it is even. Its value is five times thirteen, a contradiction.

**Theorem 1.2 (The exact minimum is twelve).**

Lean statement: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.minimum_vertexConnectivity_degree_thirteen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.minimum_vertexConnectivity_degree_thirteen` (`✓ std3`). ∎

*Resolves.* `Problems/basic-potocnik-2026-degree-thirteen-connectivity` (proved) by `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.minimum_vertexConnectivity_degree_thirteen`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"basic-potocnik-2026-degree-thirteen-connectivity","declaration_gid":"D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.minimum_vertexConnectivity_degree_thirteen","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nino Bašić; Primož Potočnik (2026). *Connectivity of graphs with two edge orbits*. DOI: [10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646). URL: <https://arxiv.org/abs/2612.18646v1>.

*Commentary.*

Every finite connected 13-regular simple graph whose full automorphism group has at most two orbits on unordered edges has vertex connectivity at least twelve, for arbitrary finite order. The join of four two-edge matchings on sixteen vertices meets those hypotheses and has a separator of size twelve. The universal lower bound makes its connectivity exactly twelve. This resolves the degree-13 instance of the question in §6.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.minimum_vertexConnectivity_degree_thirteen`
- Truth anchor: `D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.twelve_le_vertexConnectivity`
- Dependency: [D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness](DegreeThirteenWitness.md)
- Dependency: [D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms](PrimeDegreeAtoms.md)
