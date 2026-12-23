# Extremal partial trees

## Abstract

Maximizing the number of vertices and then minimizing the leaf count constrains the boundary and the leaves.

**Definition 1.1 (Admissible partial trees).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.IsBoundedTreeOn`

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.IsBoundedTreeOn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On a finite set X of vertices of G, the partial tree is a tree on X with edges in the induced graph and adjacent tree-degree sums at most k + 2.

**Theorem 1.2 (Choosing a partial tree).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.exists_extremal_tree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.exists_extremal_tree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty finite vertex set at least a singleton tree is possible. Maximize the order of an admissible partial tree and among those of maximum order minimize the leaf count.

**Theorem 1.3 (The path case).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.extremal_path_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.extremal_path_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When a maximum-order partial tree has maximum degree at most two and a boundary edge to the ambient graph, its path endpoints have ambient degree sum at most the order of the partial tree minus one under the stated size conditions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.IsBoundedTreeOn`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.exists_extremal_tree`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.extremal_path_endpoints`
- Dependency: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension](AdjacentDegreeExtension.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/HamiltonianClosure](../Walks/HamiltonianClosure.md)
