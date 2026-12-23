# Ha's Problem 4.1

## Abstract

An independent degree-sum condition guarantees a spanning tree with bounded adjacent degree sums.

Pham Hoang Ha asks whether a connected graph of order n with the following degree-sum bound must have a spanning tree with maximum adjacent degree sum at most k + 2. This is Problem 4.1 in arXiv:2611.01020v1. The minimum is taken over independent sets of size k + 1 and equals positive infinity when no such set exists.

$\left(\sigma_{k+1}\right)\left(G\right) \ge \frac{k+1}{k}(n-2)+1 \longrightarrow \left(\Delta_{2}\right)\left(G\right) \le k+2$

**Theorem 1.1 (The sufficient integer threshold).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (k : \mathbb{N}), 2 \le k \land \operatorname{Connected}\left(G\right) \land (\forall (I : \operatorname{Finset}\left(V\right)), \operatorname{Independent}\left(G, I\right) \land \operatorname{card}\left(I\right) = k+1 \Rightarrow \sum_{v \in I}\,\left(d_{G}\right)\left(v\right) \ge n-2+\left\lfloor\frac{n-2}{k}\right\rfloor+1) \longrightarrow (\exists (T : \operatorname{SimpleGraph}\left(V\right)), T \le G \land \operatorname{Tree}\left(T\right) \land (\forall (u : V), \forall (v : V), \operatorname{Adj}\left(T, u, v\right) \Rightarrow \left(d_{T}\right)\left(u\right)+\left(d_{T}\right)\left(v\right) \le k+2))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.exists_bounded_spanning_tree_of_integer_degree_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pham Hoang Ha (2026). *Spanning tree with bounded degree sum of two adjacent vertices*. DOI: [10.48550/arXiv.2611.01020](https://doi.org/10.48550/arXiv.2611.01020). URL: <https://arxiv.org/html/2611.01020v1#S4.Thmtheorem1>.

*Commentary.*

The contrapositive supplies an independent set of size k + 1 with ambient degree sum at most the threshold minus one. The hypothesis excludes that set. Subtraction at this natural-number threshold truncates at zero.

**Theorem 1.2 (The published degree-sum condition).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (k : \mathbb{N}), 2 \le k \land \operatorname{Connected}\left(G\right) \land (\forall (I : \operatorname{Finset}\left(V\right)), \operatorname{Independent}\left(G, I\right) \land \operatorname{card}\left(I\right) = k+1 \Rightarrow k(\sum_{v \in I}\,\left(d_{G}\right)\left(v\right)) \ge (k+1)(n-2)+k) \longrightarrow (\exists (T : \operatorname{SimpleGraph}\left(V\right)), T \le G \land \operatorname{Tree}\left(T\right) \land (\forall (u : V), \forall (v : V), \operatorname{Adj}\left(T, u, v\right) \Rightarrow \left(d_{T}\right)\left(u\right)+\left(d_{T}\right)\left(v\right) \le k+2))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.ha_problem_4_1` (`✓ std3`). ∎

*Resolves.* `Problems/ha-2026-adjacent-degree-spanning-tree` (proved) by `D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.ha_problem_4_1`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ha-2026-adjacent-degree-spanning-tree","declaration_gid":"D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.ha_problem_4_1","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pham Hoang Ha (2026). *Spanning tree with bounded degree sum of two adjacent vertices*. DOI: [10.48550/arXiv.2611.01020](https://doi.org/10.48550/arXiv.2611.01020). URL: <https://arxiv.org/html/2611.01020v1#S4.Thmtheorem1>.

*Commentary.*

Here n denotes the cardinality of V, G and T are finite simple graphs on V, d denotes graph degree, and T is a spanning tree because it is a tree on V with edges in G. Multiplying the printed inequality by the positive integer k yields the displayed integer hypothesis. Whenever an independent set of size k + 1 exists, n is at least three and the printed condition implies the rounded sufficient threshold.

When there is no independent set of size k + 1, the universal hypothesis has no instances. The one-vertex tree has no edges. For order two, connectedness gives the unique edge and its endpoints each have tree degree one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.exists_bounded_spanning_tree_of_integer_degree_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.ha_problem_4_1`
- Dependency: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal](AdjacentDegreeExtremal.md)
