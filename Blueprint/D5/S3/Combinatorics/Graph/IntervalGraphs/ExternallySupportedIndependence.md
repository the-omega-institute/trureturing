# Externally supported independence on interval graphs

## Abstract

Finite labelled closed intervals may be nested, coincide, touch at an endpoint, or consist of a single point. The solver returns the exact optimum cardinality. The proof certifies an attaining set.

For a support set D, remove its closed neighborhood and take all isolated vertices of the induced residual graph. Conversely, the complement of the closed neighborhood of an ESI set supports every selected vertex in the residual. The threshold equivalence holds on every finite simple graph.

**Definition 1.1 (Externally supported independence).**

$$\forall V \in \mathrm{Type}\left(i\right),\; \forall G \in \mathrm{SimpleGraph}\left(V\right),\; \forall B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(G, B\right) \Leftrightarrow \left(\mathrm{IsIndepSet}\left(G, B\right) \land \left(\forall v \in V,\; \left(\exists u \in V,\; u \in B \land \mathrm{Adj}\left(G, u, v\right)\right) \Rightarrow \left(\exists d \in V,\; \mathrm{Adj}\left(G, v, d\right) \land \left(\left(\neg d \in B\right) \land \left(\forall u \in V,\; u \in B \Rightarrow \left(\neg \mathrm{Adj}\left(G, u, d\right)\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.IsESI` (`✓ std3`).

*Citation.* Dragana Božović, Tanja Dravec and Aleksander Kelenc (2026). *Externally supported independence in split and proper interval graphs*. DOI: [10.48550/arXiv.2611.28073](https://doi.org/10.48550/arXiv.2611.28073). URL: <https://arxiv.org/abs/2611.28073v1>.

*Commentary.*

Every neighbor of the independent set has a neighbor outside its closed neighborhood.

**Definition 1.2 (Residual after deleting the support neighborhood).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall G \in \mathrm{SimpleGraph}\left(V\right),\; [\mathrm{DecidableRel}\left(\mathrm{Adj}\left(G\right)\right)] \forall D \in \mathrm{Finset}\left(V\right),\; \forall v \in V,\; v \in \mathrm{residual}\left(G, D\right) \Leftrightarrow \left(\left(\neg v \in D\right) \land \left(\forall u \in V,\; u \in D \Rightarrow \left(\neg \mathrm{Adj}\left(G, u, v\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.residual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A retained vertex is outside D and has no neighbor in D.

**Definition 1.3 (Isolated vertices of an induced subgraph).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall G \in \mathrm{SimpleGraph}\left(V\right),\; [\mathrm{DecidableRel}\left(\mathrm{Adj}\left(G\right)\right)] \forall D \in \mathrm{Finset}\left(V\right),\; \forall v \in V,\; v \in \mathrm{isolated}\left(G, D\right) \Leftrightarrow \left(v \in D \land \left(\forall u \in V,\; u \in D \Rightarrow \left(\neg \mathrm{Adj}\left(G, v, u\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.isolated` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the adjacency test to the given induced vertex set.

**Theorem 1.4 (Every support set yields an ESI set).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall G \in \mathrm{SimpleGraph}\left(V\right),\; [\mathrm{DecidableRel}\left(\mathrm{Adj}\left(G\right)\right)] \forall D \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(G, \mathrm{isolated}\left(G, \mathrm{residual}\left(G, D\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.isolated_residual_isESI` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Residual isolation forces the neighbors of selected vertices into the open neighborhood of the support.

**Theorem 1.5 (An ESI set survives in the residual isolates).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall G \in \mathrm{SimpleGraph}\left(V\right),\; [\mathrm{DecidableRel}\left(\mathrm{Adj}\left(G\right)\right)] \forall B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(G, B\right) \Rightarrow B \subseteq \mathrm{isolated}\left(G, \mathrm{residual}\left(G, \mathrm{residual}\left(G, B\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.esi_subset_residual_isolates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the complement of the closed neighborhood of B as the support.

**Theorem 1.6 (Threshold reduction to residual isolates).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall G \in \mathrm{SimpleGraph}\left(V\right),\; [\mathrm{DecidableRel}\left(\mathrm{Adj}\left(G\right)\right)] \forall k \in \mathrm{Nat},\; \left(\exists B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(G, B\right) \land k \le \mathrm{card}\left(B\right)\right) \Leftrightarrow \left(\exists D \in \mathrm{Finset}\left(V\right),\; k \le \mathrm{card}\left(\mathrm{isolated}\left(G, \mathrm{residual}\left(G, D\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.esi_threshold_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two constructive directions give the same feasible thresholds.

The interval dynamic program decomposes the support into strictly separated components. A feasible span is covered on the integer grid by labels contained in it. Even ranks leave a grid point between distinct consecutive endpoints. Isolation contributes independently in each open gap.

**Definition 1.7 (Integer grid coverage).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall D \in \mathrm{Finset}\left(V\right),\; \forall a \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; \mathrm{covers}\left(I, D, a, b\right) \Leftrightarrow \left(\forall x \in \mathrm{Nat},\; \left(x < b + 1 \land a \le x\right) \Rightarrow \left(\exists d \in V,\; d \in D \land \left(\mathrm{left}\left(I, d\right) \le x \land x \le \mathrm{right}\left(I, d\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.covers` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use every integer from a through b, including both endpoints.

**Definition 1.8 (Feasible support spans).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall a \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; \mathrm{feasible}\left(I, a, b\right) \Leftrightarrow \left(a \le b \land \mathrm{covers}\left(I, \mathrm{contained}\left(I, a, b\right), a, b\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.feasible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The contained family consists of all input intervals whose left endpoints are at least a and right endpoints are at most b.

**Theorem 1.9 (Avoiding a covered span).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall D \in \mathrm{Finset}\left(V\right),\; \forall a \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; a \le b \Rightarrow \left(D \subseteq \mathrm{contained}\left(I, a, b\right) \Rightarrow \left(\mathrm{covers}\left(I, D, a, b\right) \Rightarrow \left(\forall v \in V,\; \left(\forall d \in V,\; d \in D \Rightarrow \left(\neg \mathrm{meets}\left(I, d, v\right)\right)\right) \Leftrightarrow \left(\mathrm{right}\left(I, v\right) < a \lor b < \mathrm{left}\left(I, v\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.avoids_cover_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every vertex avoiding the support is strictly on one side of a covered span.

**Theorem 1.10 (Feasible spans use input endpoints).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall a \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; \mathrm{feasible}\left(I, a, b\right) \Rightarrow \left(\left(\exists u \in V,\; \mathrm{left}\left(I, u\right) = a\right) \land \left(\exists v \in V,\; \mathrm{right}\left(I, v\right) = b\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.feasible_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coverage at the two endpoints finds intervals attaining those endpoints.

**Theorem 1.11 (Extracting the first support component).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall D \in \mathrm{Finset}\left(V\right),\; \mathrm{Nonempty}\left(D\right) \Rightarrow \left(\exists a \in \mathrm{Nat},\; \exists b \in \mathrm{Nat},\; a \le b \land \left(\mathrm{feasible}\left(I, a, b\right) \land \left(\left(\exists d \in V,\; d \in D \land \mathrm{left}\left(I, d\right) = a\right) \land \left(\left(\exists d \in V,\; d \in D \land \mathrm{right}\left(I, d\right) = b\right) \land \left(\mathrm{covers}\left(I, \mathrm{inter}\left(D, \mathrm{contained}\left(I, a, b\right)\right), a, b\right) \land \left(\forall d \in V,\; d \in D \Rightarrow \left(d \in \mathrm{contained}\left(I, a, b\right) \lor b < \mathrm{left}\left(I, d\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.first_component` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the minimum support left endpoint and the largest support right endpoint reached by full coverage.

**Theorem 1.12 (The first component splits the score).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall p \in \mathrm{Nat},\; \forall a \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; \forall D \in \mathrm{Finset}\left(V\right),\; \forall T \in \mathrm{Finset}\left(V\right),\; p < a \Rightarrow \left(a \le b \Rightarrow \left(D \subseteq \mathrm{contained}\left(I, a, b\right) \Rightarrow \left(\mathrm{covers}\left(I, D, a, b\right) \Rightarrow \left(\left(\forall v \in V,\; v \in T \Rightarrow b < \mathrm{left}\left(I, v\right)\right) \Rightarrow \mathrm{score}\left(I, p, D \cup T\right) = \mathrm{reward}\left(I, p, a\right) + \mathrm{score}\left(I, b, T\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.score_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Residual intervals in the gap and in the remaining suffix have no cross edges.

**Theorem 1.13 (Empty support leaves the last gap).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall p \in \mathrm{Nat},\; \forall M \in \mathrm{Nat},\; \left(\forall v \in V,\; \mathrm{right}\left(I, v\right) \le M\right) \Rightarrow \mathrm{score}\left(I, p, \emptyset\right) = \mathrm{reward}\left(I, p, M + 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.score_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The upper endpoint bound makes the right sentinel strict.

**Theorem 1.14 (Suffix table bound and attainment).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall M \in \mathrm{Nat},\; \left(\forall v \in V,\; \mathrm{right}\left(I, v\right) \le M\right) \Rightarrow \left(\forall k \in \mathrm{Nat},\; k \le M + 1 \Rightarrow \left(\forall p \in \mathrm{Nat},\; M + 1 - k \le p \Rightarrow \left(p \le M \Rightarrow \left(\left(\forall D \in \mathrm{Finset}\left(V\right),\; \left(\forall v \in V,\; v \in D \Rightarrow p < \mathrm{left}\left(I, v\right)\right) \Rightarrow \mathrm{score}\left(I, p, D\right) \le \mathrm{getD}\left(\mathrm{table}\left(I, M, k\right), p - \left(M + 1 - k\right), 0\right)\right) \land \left(\exists D \in \mathrm{Finset}\left(V\right),\; \left(\forall v \in V,\; v \in D \Rightarrow p < \mathrm{left}\left(I, v\right)\right) \land \mathrm{score}\left(I, p, D\right) = \mathrm{getD}\left(\mathrm{table}\left(I, M, k\right), p - \left(M + 1 - k\right), 0\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.table_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each stored entry bounds all admissible support sets and has an attaining support set. The recurrence chooses a feasible next component, adds the preceding gap score and reads the stored suffix; it also considers stopping with the last gap.

**Theorem 1.15 (The grid score gives the attained ESI optimum).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall M \in \mathrm{Nat},\; \left(\forall v \in V,\; \mathrm{right}\left(I, v\right) \le M\right) \Rightarrow \left(\left(\forall v \in V,\; 0 < \mathrm{left}\left(I, v\right)\right) \Rightarrow \left(\left(\forall B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(\mathrm{graph}\left(I\right), B\right) \Rightarrow \mathrm{card}\left(B\right) \le \mathrm{optimum}\left(I, M\right)\right) \land \left(\exists B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(\mathrm{graph}\left(I\right), B\right) \land \mathrm{card}\left(B\right) = \mathrm{optimum}\left(I, M\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.optimum_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive left endpoints make zero the initial boundary.

**Theorem 1.16 (The grid optimum decides each threshold).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall M \in \mathrm{Nat},\; \left(\forall v \in V,\; \mathrm{right}\left(I, v\right) \le M\right) \Rightarrow \left(\left(\forall v \in V,\; 0 < \mathrm{left}\left(I, v\right)\right) \Rightarrow \left(\forall k \in \mathrm{Nat},\; k \le \mathrm{optimum}\left(I, M\right) \Leftrightarrow \left(\exists B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(\mathrm{graph}\left(I\right), B\right) \land k \le \mathrm{card}\left(B\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.optimum_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The optimal value bounds every ESI set and is attained.

Rank compression gives two times the number of strictly smaller distinct endpoints plus two. The resulting natural endpoints are positive and at most four times the number of labels plus two.

**Theorem 1.17 (Rank compression preserves intersection).**

$$\forall V \in \mathrm{Type}\left(i\right),\; \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{LinearOrder}\left(A\right)] \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \left(\forall u \in V,\; \forall v \in V,\; \mathrm{meets}\left(\mathrm{compress}\left(l, r\right), u, v\right) \Leftrightarrow \left(l\left(u\right) \le r\left(v\right) \land l\left(v\right) \le r\left(u\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.compress_meets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The closed-interval comparisons preserve equality and order.

**Theorem 1.18 (Rank compression preserves the labelled graph).**

$$\forall V \in \mathrm{Type}\left(i\right),\; \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{LinearOrder}\left(A\right)] \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \mathrm{graph}\left(\mathrm{compress}\left(l, r\right)\right) = \mathrm{originalGraph}\left(l, r\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.compress_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct labels are adjacent exactly when their intervals intersect.

**Definition 1.19 (The executable represented optimum).**

$$\forall V \in \mathrm{Type}\left(i\right),\; \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] [\mathrm{LinearOrder}\left(A\right)] \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \mathrm{solve}\left(l, r\right) = \mathrm{optimum}\left(\mathrm{compress}\left(l, r\right), 4 \cdot \mathrm{card}\left(V\right) + 2\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solve` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The suffix table starts at the zero sentinel. Its first cell is the optimum.

**Theorem 1.20 (The solver decides each represented threshold).**

$$\forall V \in \mathrm{Type}\left(i\right),\; \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] [\mathrm{LinearOrder}\left(A\right)] \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \left(\forall k \in \mathrm{Nat},\; k \le \mathrm{solve}\left(l, r\right) \Leftrightarrow \left(\exists B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(\mathrm{originalGraph}\left(l, r\right), B\right) \land k \le \mathrm{card}\left(B\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solve_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement covers every natural threshold, including zero.

**Theorem 1.21 (Threshold transfer to matching adjacency).**

$$\forall V \in \mathrm{Type}\left(i\right),\; \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] [\mathrm{LinearOrder}\left(A\right)] \forall G \in \mathrm{SimpleGraph}\left(V\right),\; \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \left(\left(\forall u \in V,\; \forall v \in V,\; \mathrm{Adj}\left(G, u, v\right) \Leftrightarrow \left(u \neq v \land \left(l\left(u\right) \le r\left(v\right) \land l\left(v\right) \le r\left(u\right)\right)\right)\right) \Rightarrow \left(\forall k \in \mathrm{Nat},\; k \le \mathrm{solve}\left(l, r\right) \Leftrightarrow \left(\exists B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(G, B\right) \land k \le \mathrm{card}\left(B\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solve_graph_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dragana Božović, Tanja Dravec and Aleksander Kelenc (2026). *Externally supported independence in split and proper interval graphs*. DOI: [10.48550/arXiv.2611.28073](https://doi.org/10.48550/arXiv.2611.28073). URL: <https://arxiv.org/abs/2611.28073v1>.

*Acknowledgement.* Kellogg S. Booth and George S. Lueker (1976). *Testing for the consecutive ones property, interval graphs, and graph planarity using PQ-tree algorithms*. DOI: [10.1016/S0022-0000(76)80045-1](https://doi.org/10.1016/S0022-0000(76)80045-1). URL: <https://doi.org/10.1016/S0022-0000(76)80045-1>.

*Acknowledgement.* D. R. Fulkerson and O. A. Gross (1965). *Incidence matrices and interval graphs*. DOI: [10.2140/pjm.1965.15.835](https://doi.org/10.2140/pjm.1965.15.835). URL: <https://msp.org/pjm/1965/15-3/pjm-v15-n3-p11-s.pdf>.

*Commentary.*

The graph is supplied with a matching interval representation. In the adjacency-list application, Booth–Lueker PQ-tree recognition and a consecutive maximal-clique order supply this representation externally. Each vertex interval runs from its first clique position to its last.

**Theorem 1.22 (The solver gives the exact attained optimum).**

$$\forall V \in \mathrm{Type}\left(i\right),\; \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] [\mathrm{LinearOrder}\left(A\right)] \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \left(\left(\forall B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(\mathrm{originalGraph}\left(l, r\right), B\right) \Rightarrow \mathrm{card}\left(B\right) \le \mathrm{solve}\left(l, r\right)\right) \land \left(\exists B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(\mathrm{originalGraph}\left(l, r\right), B\right) \land \mathrm{card}\left(B\right) = \mathrm{solve}\left(l, r\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solve_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The executable result is a cardinality. The existential conclusion certifies attainment.

The metered fold adds fixed charges for candidate pairs, finite coverage scans, gap isolation checks and list lookups. The operation model gives unit cost to rank accesses and arithmetic on ranks and counts. An additional factor budgets repeated rank computation when input comparisons, endpoint lookup and vertex equality are primitive. The stated bounds concern those charges. Readout notation suppresses the proof argument certifying that each left endpoint is at most its right endpoint. A separate mathematical algorithm computes gap weights and feasible spans by sweeps in quadratic word time and linear working space, including witness recovery.

**Theorem 1.23 (The metered table has the same scores).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall M \in \mathrm{Nat},\; \forall k \in \mathrm{Nat},\; \mathrm{fst}\left(\mathrm{tableMetered}\left(I, M, k\right)\right) = \mathrm{table}\left(I, M, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.tableMetered_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The combined fold takes the maximum of the scores and adds the charges.

**Theorem 1.24 (Quintic bound with unit rank access).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall I \in \mathrm{Representation}\left(V\right),\; \forall M \in \mathrm{Nat},\; M \le 4 \cdot \mathrm{card}\left(V\right) + 2 \Rightarrow \mathrm{snd}\left(\mathrm{tableMetered}\left(I, M, M + 1\right)\right) \le 65536 \cdot \left(\mathrm{card}\left(V\right) + 1\right)^{5}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.polynomial_work` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are at most M plus one rows and the square of M plus one candidate pairs per row.

**Definition 1.25 (Optimum and charge from the metered table).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{LinearOrder}\left(A\right)] \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \mathrm{solveMetered}\left(l, r\right) = \mathrm{pair}\left(\mathrm{getD}\left(\mathrm{fst}\left(\mathrm{tableMetered}\left(\mathrm{compress}\left(l, r\right), 4 \cdot \mathrm{card}\left(V\right) + 2, 4 \cdot \mathrm{card}\left(V\right) + 2 + 1\right)\right), 0, 0\right), \mathrm{snd}\left(\mathrm{tableMetered}\left(\mathrm{compress}\left(l, r\right), 4 \cdot \mathrm{card}\left(V\right) + 2, 4 \cdot \mathrm{card}\left(V\right) + 2 + 1\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solveMetered` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first component is the first score from the rank-bounded table. The second component carries the accumulated charge.

**Theorem 1.26 (Metered correctness and the quintic bound).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{LinearOrder}\left(A\right)] \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \left(\forall k \in \mathrm{Nat},\; \left(k \le \mathrm{fst}\left(\mathrm{solveMetered}\left(l, r\right)\right) \Leftrightarrow \left(\exists B \in \mathrm{Finset}\left(V\right),\; \mathrm{IsESI}\left(\mathrm{originalGraph}\left(l, r\right), B\right) \land k \le \mathrm{card}\left(B\right)\right)\right) \land \mathrm{snd}\left(\mathrm{solveMetered}\left(l, r\right)\right) \le 65536 \cdot \left(\mathrm{card}\left(V\right) + 1\right)^{5}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solveMetered_exact` (`✓ std3`). ∎

*Resolves.* `Problems/bozovic-dravec-kelenc-question-1` (proved) by `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solveMetered_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bozovic-dravec-kelenc-question-1","declaration_gid":"D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solveMetered_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

The same metered run gives the exact decision value and the representation-level charge.

**Theorem 1.27 (Polynomial bound with repeated rank computation).**

$$\forall V \in \mathrm{Type}\left(i\right),\; [\mathrm{Fintype}\left(V\right)] [\mathrm{DecidableEq}\left(V\right)] \forall A \in \mathrm{Type}\left(j\right),\; [\mathrm{LinearOrder}\left(A\right)] \forall l \in V \to A,\; \forall r \in V \to A,\; \left(\forall v \in V,\; l\left(v\right) \le r\left(v\right)\right) \Rightarrow \mathrm{comparisonBudget}\left(l, r\right) \le 4194304 \cdot \left(\mathrm{card}\left(V\right) + 1\right)^{7}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.polynomial_comparisons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The comparison budget multiplies the representation-level charge by 64 times the square of the vertex count plus one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.IsESI`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.avoids_cover_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.compress_graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.compress_meets`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.covers`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.esi_subset_residual_isolates`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.esi_threshold_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.feasible`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.feasible_endpoints`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.first_component`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.isolated`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.isolated_residual_isESI`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.optimum_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.optimum_threshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.polynomial_comparisons`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.polynomial_work`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.residual`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.score_empty`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.score_split`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solve`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solveMetered`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solveMetered_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solve_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solve_graph_threshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.solve_threshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.tableMetered_value`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.table_exact`
