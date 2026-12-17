# Intermediate-fault dual visibility

## Abstract

Satisfiability reduces to existence of a fault-tolerant dual set in a graph of diameter two.

**Definition 1.1 (The dual shortest-path condition).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.DualShortest`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.DualShortest` (`✓ std3`).

*Citation.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For every distinct nonadjacent pair with both endpoints selected or both unselected, there must be k + 1 internally vertex-disjoint shortest paths in the original graph. All their internal vertices must be outside the selection. This is Definition 2.2(iii) of Cicerone.

**Theorem 1.2 (The graph construction and its size).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.constructor_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.constructor_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

Take n ≥ 3 variables and a list of m clauses, each with exactly three literals on distinct variables. Repeated clauses and the empty list are allowed. Put u = n + 10, d = m(n + 13) + n + 20, D = 2d − 1, and p = d − n − 8.

Build H from one complementary literal pair per variable and a triangle per clause. Join each triangle vertex to each of the clause’s literals. Add u helper vertices per clause, each joined to the three triangle vertices and the three literals. Attach p private leaves to each triangle vertex and enough private leaves to each literal to give it degree d. Add D + 2 isolated vertices and take G to be the complement of H.

The isolated vertices in H give a common neighbor in G for each distinct nonadjacent pair. The complementary literal pairs supply nonedges, so G is connected and has diameter exactly two. For any selection and fault level, the shortest-path condition at a nonedge is equivalent to having at least one more available common neighbor than the fault level. With N vertices the minimum and maximum numbers of internally disjoint original shortest paths at nonedges are k = N − D − 1 = N − 2d and N − d − 1. They are attained at a complementary literal pair and a literal with a private leaf, respectively, and 1 ≤ k < N − d − 1.

An edge of H with both endpoints in the same membership class must have at most D vertices in the union of its two H-neighborhoods and the selection. A complementary pair has 2d vertices in its neighborhood union, forcing exactly one selected literal per variable. A clause edge has 2d − n vertices in its union. If the induced assignment falsifies that clause, the triangle has a same-class edge and its union misses all n selected literals, violating the bound.

Conversely, select only the literals made true by a satisfying assignment. Every complementary pair is split and every clause edge already has a selected literal in its union. A triangle-to-literal edge has at least u common H-neighbors. On each other edge one endpoint has H-degree at most six. The degree and intersection bounds give the required inequality on these edges.

The exact count satisfies N + 2mu + 6m = 2nd + 3mp + D + 2, and N is at most 4(n + m + 20)³. With unary headers consisting of N and k ones each followed by a zero and a full row-major adjacency matrix, the prescribed bit length N + 1 + k + 1 + N² is at most 36(n + m + 20)⁶.

**Theorem 1.3 (Exact-three CNF words).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.encoded_exact_three_iff_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.encoded_exact_three_iff_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

The source word starts with the unary clause count. Each clause encodes its unary length, then its literals in order. Each literal begins with its sign bit, one for positive, followed by its unary variable index. Each unary numeral ends in a zero.

The word is in the satisfiable exact-three language exactly when it encodes a well-formed clause list whose constructed graph has a dual set at its prescribed fault level. Preserve the original clause and slot order and append one all-negative clause on three fresh variables. Extending an assignment by setting these variables false satisfies the appended clause, and restricting a graph-derived assignment satisfies the original list. The appended clause also gives the empty formula a valid constructor input.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.DualShortest`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.constructor_correct`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction.encoded_exact_three_iff_dual`
- Dependency: [D5/S0/Computability/BinaryMachine/UnaryWords](../../../../S0/Computability/BinaryMachine/UnaryWords.md)
