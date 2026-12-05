# An Exact Cover reduction for ternary adjacency kernels

## Abstract

Exact Cover determines whether the incidence graph has ternary kernel defect zero or one.

For a finite Boolean incidence matrix M, Exact Cover asks for a zero-one vector x with Mx equal to the all-ones vector. The reduction uses equations t+s=0, x_i+y_i+s=0, (Mx)_j+u_j+s=0, u_j+v_j+s=0 and u_j+w_j+t=0. Let B be their zero-one coefficient matrix. The graph has one vertex for each equation and variable, and an edge for each coefficient one. Write G for this graph, A for its real adjacency matrix, E for the equation vertices, and V for the variable vertices.

**Theorem 1.1 (The incidence graph is connected and bipartite).**

$$Connected(G) \land BipartiteWith(G,E,V)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TernaryKernel/ExactCover.graph_connected_bipartite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two vertex types form the bipartition. Each row meets s or t, which are joined through the balance row. Every variable appears in a row. Both index types may be empty.

**Theorem 1.2 (Exact Cover and the ternary basis property).**

$$TernaryBasis(A) \iff ExactCover(M)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TernaryKernel/ExactCover.hasTernaryBasis_iff_exactCover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pivot equations make B surjective. The transpose thus has zero kernel, so the adjacency kernel is zero on the equation side and is ker B on the variable side. It is freely parametrized by t and x. With t=0, each coordinate unit vector for x has a ternary lift, since its image under M is a zero-one column. These lifts span the entire hyperplane t=0. Any ternary kernel vector outside that hyperplane can be signed so that t=1. The choice equations force x to be zero-one, and the upper and lower equations force u=0, giving Mx=1. A cover supplies a ternary lift with t=1, which spans the remaining direction together with the hyperplane.

**Theorem 1.3 (The defect is zero or one).**

$$(ExactCover(M) \implies \Delta(A)=0) \land (\neg ExactCover(M) \implies \Delta(A)=1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TernaryKernel/ExactCover.defect_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The defect subtracts the dimension of the ternary span from the kernel dimension. With a cover this span fills the kernel. Without a cover it is the kernel of the surjective functional extracting t, so its codimension is one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TernaryKernel/ExactCover.defect_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/TernaryKernel/ExactCover.graph_connected_bipartite`
- Truth anchor: `D5/S3/Combinatorics/Graph/TernaryKernel/ExactCover.hasTernaryBasis_iff_exactCover`
- Dependency: [D5/S3/Combinatorics/Graph/TernaryKernel/Fibers](Fibers.md)
