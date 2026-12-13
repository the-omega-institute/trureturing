# Regular graphs with a medico vertex

## Abstract

Every finite connected regular graph with a medico vertex is isomorphic to the Hamming hypercube.

**Theorem 1.1 (Yan, Xie, Huang and Xu’s Problem 5.1).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube.yan_xie_huang_xu_problem_5_1`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube.yan_xie_huang_xu_problem_5_1` (`✓ std3`). ∎

*Resolves.* `Problems/yan-xie-huang-xu-2026-problem-5-1` (proved) by `D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube.yan_xie_huang_xu_problem_5_1`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"yan-xie-huang-xu-2026-problem-5-1","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube.yan_xie_huang_xu_problem_5_1","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Meilin Yan, Yan-Ting Xie, Zhaoman Huang, and Shou-Jun Xu (2026). *Modularity and hypercube characterizations for k-median graphs*. DOI: [10.48550/arXiv.2612.06800](https://doi.org/10.48550/arXiv.2612.06800). URL: <https://arxiv.org/abs/2612.06800v1>.

*Commentary.*

Let G be a finite connected simple graph of degree r at every vertex. Suppose some root has a unique median with every pair of vertices. Then G is isomorphic to the graph on Boolean strings of length r, where adjacency is Hamming distance one. This covers every positive k in the paper's k-median hypothesis, with no induced-subgraph exclusion, and includes degree zero.

Rank a vertex by its distance from the root. The two distances from the rooted median to the endpoints of an edge sum to one, which forces the endpoints to have consecutive ranks. For a vertex v write l(v) and u(v) for its numbers of lower and upper neighbors. Two distinct lower neighbors of a vertex have a unique common lower neighbor, their rooted median. A pair at the same rank can have at most one common upper neighbor. If it had two, both members of the pair would be rooted medians of those upper neighbors.

Send an ordered pair of lower neighbors with its upper center to the same ordered endpoints with their common lower center. The uniqueness of the upper center makes this map injective. The two wedge counts agree. Indeed, l(v) + u(v) = r and the sums of l and u both count the oriented edges, so the summed difference of l(v)(l(v) - 1) and u(v)(u(v) - 1) vanishes. The map is therefore surjective, completing every pair of upper neighbors to a square.

Every vertex of positive rank has a predecessor on a shortest path. If a vertex v of rank at least two has exactly one predecessor p, choose such a v of maximal rank. Each successor of v has another predecessor q. The lower square through v and q must meet at p, so q is a successor of p different from v. Two successors of v cannot use the same q, by uniqueness of the upper center. This injects the successors of v into the successors of p other than v. But v has r - 1 successors and p has at most r - 2 besides v. For a vertex at rank two, fix one predecessor a. Each other root neighbor b completes the pair a, b upward to a successor of a. Every successor of a is reached since it has a second predecessor. Both sets have r - 1 elements, so each such successor has exactly one predecessor besides a.

Label v by the set of root neighbors on shortest paths to v. Labels grow along upward edges, and at rank at least two each label element occurs in some predecessor's label. Inductively the label of a rank-i vertex has size i and uniquely realizes its subset. The root has empty label and its neighbors have the singleton labels. The induction also tracks inclusion between consecutive ranks and the indegree of each vertex.

At rank i + 2, labels of distinct predecessors have size i + 1 and intersect in exactly i elements. The lower square supplies the i-element subset, and the two labels are distinct by induction. Fix two labels C with a added and C with b added. If a third predecessor carries a coordinate c outside their union, intersecting its label with each of the first two forces its label to be C with c added. At rank two this contradicts the predecessor count.

For i positive, delete s from C to get D. The preceding layers realize D with a added and D with b added, and at rank i + 1 they realize w with label D with both a and b added. If w were a predecessor of the original vertex v, its label and the third predecessor's label would intersect in only i - 1 coordinates. Thus w is not adjacent to v. Their ranks differ by one, and a three-edge path joins them through the label D with a added and the first predecessor. The distance is exactly three by parity. The two rank-i vertices then both lie between the root and w, between the root and v, and between w and v. This contradicts uniqueness of the rooted median. Hence the label of v is the union of any two predecessor labels.

For a vertex p of rank i + 1, each unused coordinate can be added by replacing one used coordinate in its label and completing an upper square with the replacement vertex. The union rule gives the desired successor label. Distinct added coordinates give distinct successors. There are r - (i + 1) unused coordinates and the same number of successors by the indegree induction and regularity. Thus each extension is realized by exactly one successor. For any consecutive-rank inclusion into the label of v, compare the smaller label with that of a known predecessor of v. If the labels differ, their union is the label of v. Their upper square and uniqueness of that predecessor's extension give the desired edge into v. Each subset of size i + 2 now occurs by extending any one-element deletion, and its realization is independent of the deletion by the edge characterization and successor uniqueness. Counting the deletions gives indegree i + 2.

Consequently the labels biject the vertices with all subsets of the r root neighbors, and two vertices are adjacent exactly when their labels differ by one element. Number the root neighbors and take indicator functions. Their Hamming distance is the cardinality of the symmetric difference, giving the graph isomorphism. In dimension zero there is one indicator function on the empty coordinate set.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube.yan_xie_huang_xu_problem_5_1`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph](MedicoConvexSubgraph.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube](MedicoPartialCube.md)
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube](../Hypercube.md)
