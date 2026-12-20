# Connectivity after bounded deletions

## Abstract

For each allowed deletion, any component with an edge must contain more than half the original vertices.

Let H and J be simple graphs on the same finite vertex set V, with H contained in J. For a fixed natural number r, let L be the vertices of H of degree at most r and let B be the external-neighbor set in H. The small-side hypothesis applies to all subsets of size between two and the floor of half the order.

**Theorem 1.1 (Connectivity after bounded deletions).**

$$\begin{aligned}H \subseteq J \land (\forall A \subseteq V, 2 \le |A| \le \lfloor|V|/2\rfloor \land Conn(H[A]) \implies |B(A)| > r),\\|L| < |V|-r, \forall u,v \in L, u\sim_J v \implies u\sim_H v, \forall v \in V, deg_J(v) \ge r+1\\\implies \forall T \subseteq V, |T| \le r \implies Conn(J[V\setminus T]).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/DeletionConnectivity.connected_after_deleting_of_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each allowed deletion, any component with an edge must contain more than half the original vertices. The low-degree count guarantees that such a component exists. Every other survivor is initially isolated and attaches to that same component once the minimum degree reaches the threshold.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/DeletionConnectivity.connected_after_deleting_of_le`
