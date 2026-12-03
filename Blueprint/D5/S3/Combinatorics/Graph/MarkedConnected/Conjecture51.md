# Alghafri–Dossou-Olory Conjecture 51

## Abstract

Connected induced sets containing every mark satisfy the triangular gap lower bound.

**Definition 1.1 (Count of connected marked supersets).**

Lean statement: `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.markedCount`

*Formalization.* `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.markedCount` (`✓ std3`).

*Citation.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

On a finite vertex type, count the finite vertex subsets A for which S is a subset of A and the simple graph induced by G on A is connected. Connectivity includes nonemptiness.

**Definition 1.2 (Minimum triangular cost).**

Lean statement: `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.gapMinimum`

*Formalization.* `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.gapMinimum` (`✓ std3`).

*Citation.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

For natural numbers ell and m, take the infimum in the naturals of the costs of all functions g from Fin ell to the naturals whose sum equals m. The cost is the sum of binomial coefficients choose(g(i)+1,2). For positive ell this is the minimum over a nonempty set of costs and agrees with the triangular gap cost in Section 8.3.

**Theorem 1.3 (The marked-set bound from an st-order).**

Lean statement: `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.markedCount_of_stOrder`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.markedCount_of_stOrder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. URL: <https://arxiv.org/abs/2612.00029v1>.

*Acknowledgement.* Shimon Even, Robert Endre Tarjan (1976). *Computing an st-numbering*. DOI: [10.1016/0304-3975(76)90086-4](https://doi.org/10.1016/0304-3975(76)90086-4). URL: <https://doi.org/10.1016/0304-3975(76)90086-4>.

*Commentary.*

Let V be finite and G a connected simple graph. Let s,t and r form an st-order on the full vertex set. For every finite set S containing s, the marked count is at least one plus gapMinimum applied to the cardinality of S and the number of unmarked vertices. Assign each unmarked vertex to its most recent marked predecessor. The gap sizes sum to the number of unmarked vertices. For each unordered pair of vertices in a gap, allowing equal endpoints, delete the closed rank interval between them. The prefix stays connected to s and any surviving suffix stays connected to t. The edge st joins the two surviving pieces. No mark is deleted. Distinct endpoint pairs give distinct complements, and the full vertex set supplies one additional connected set.

**Theorem 1.4 (Conjecture 51).**

Lean statement: `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.conjecture51`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.conjecture51` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. URL: <https://arxiv.org/abs/2612.00029v1>.

*Acknowledgement.* Shimon Even, Robert Endre Tarjan (1976). *Computing an st-numbering*. DOI: [10.1016/0304-3975(76)90086-4](https://doi.org/10.1016/0304-3975(76)90086-4). URL: <https://doi.org/10.1016/0304-3975(76)90086-4>.

*Commentary.*

For every finite simple graph G with at least three vertices, assume G is connected and every graph obtained by deleting one vertex is connected. For every nonempty finite marked subset S, markedCount G S is at least 1 + gapMinimum(|S|, |V| - |S|). Choose a marked vertex s and a neighbor t, use the st-order existence theorem for that edge, and apply the marked-set bound. This gives the asserted inequality for every 2-connected graph in the stated class.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.conjecture51`
- Truth anchor: `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.gapMinimum`
- Truth anchor: `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.markedCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.markedCount_of_stOrder`
- Dependency: [D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering](STNumbering.md)
