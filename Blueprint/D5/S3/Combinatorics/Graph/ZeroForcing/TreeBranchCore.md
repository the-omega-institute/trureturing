# The branch core of a finite tree

## Abstract

Branch vertices and the paths joining them constrain the connected zero forcing sets of a tree.

**Theorem 1.1 (Mandatory branch vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.branch_mem_connected_forcing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.branch_mem_connected_forcing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In an acyclic graph, a vertex with three pairwise distinct neighbors belongs to every connected zero forcing set. Deleting the vertex separates the three neighbors. A connected initial set missing that vertex can meet at most one of these components. The first force into either of the other two would face two white neighbors.

**Theorem 1.2 (Degree one and a unique neighbor).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.leaf_iff_unique_neighbor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.leaf_iff_unique_neighbor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The neighbor set of a vertex has cardinality one exactly when there is a unique adjacent vertex.

**Theorem 1.3 (A low coefficient or a bound on the total).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.tree_coefficient_or_prefix_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.tree_coefficient_or_prefix_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite tree of order n with p at least three leaves, either its degree-p coefficient is p or its total number of connected zero forcing sets is at most the product of p positive integer factors whose sum is at most n + p − 2. Every forcing set contains the core spanned by the branch vertices. Each component outside the core attaches at a unique edge and is a path, with one leaf at the far end. The connected vertex sets containing the core are determined by the lengths of their prefixes on these paths. A singleton core gives a spider.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.branch_mem_connected_forcing`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.leaf_iff_unique_neighbor`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.tree_coefficient_or_prefix_bound`
- Dependency: [D5/S3/Combinatorics/GeneralizedPetersen/ZeroForcingThree](../../GeneralizedPetersen/ZeroForcingThree.md)
- Dependency: [D5/S3/Combinatorics/Graph/LinearForests/TreePathCuts](../LinearForests/TreePathCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ConnectedForcingCrossingRefutation](ConnectedForcingCrossingRefutation.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/CrossingSmallestOrder](CrossingSmallestOrder.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SpiderConnectedForcing](SpiderConnectedForcing.md)
