# Ear insertion and st-orders

## Abstract

A finite simple graph with connected vertex deletions admits an st-order along a chosen edge.

**Definition 1.1 (An st-order on a vertex set).**

Lean statement: `D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.STOrderOn`

*Formalization.* `D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.STOrderOn` (`✓ std3`).

*Citation.* Shimon Even, Robert Endre Tarjan (1976). *Computing an st-numbering*. DOI: [10.1016/0304-3975(76)90086-4](https://doi.org/10.1016/0304-3975(76)90086-4). URL: <https://doi.org/10.1016/0304-3975(76)90086-4>.

*Commentary.*

For a simple graph G on V, vertices s and t, a subset A of V, and a natural rank function r on V, the structure requires injectivity of r on A, membership of s and t in A, adjacency of s to t, an earlier adjacent vertex in A for each vertex of A other than s, and a later adjacent vertex in A for each vertex of A other than t.

**Theorem 1.2 (Existence of an st-order).**

Lean statement: `D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.exists_stOrder`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.exists_stOrder` (`✓ std3`). ∎

*Citation.* Shimon Even, Robert Endre Tarjan (1976). *Computing an st-numbering*. DOI: [10.1016/0304-3975(76)90086-4](https://doi.org/10.1016/0304-3975(76)90086-4). URL: <https://doi.org/10.1016/0304-3975(76)90086-4>.

*Commentary.*

For any finite vertex type, simple graph G, and adjacent vertices s and t, suppose that for every vertex z the induced graph on the complement of z is preconnected. Then there exists a natural rank function whose st-order is valid on the full vertex set. Start with the edge st. Each component of the unnumbered complement has two distinct attachments to the numbered set, by preconnectivity after deletion of one attachment. Choose a simple path between the attachments through the unnumbered component. Insert its vertices in path order between the two existing ranks. The earlier and later neighbor properties are preserved and the unnumbered set strictly decreases.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.STOrderOn`
- Truth anchor: `D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.exists_stOrder`
