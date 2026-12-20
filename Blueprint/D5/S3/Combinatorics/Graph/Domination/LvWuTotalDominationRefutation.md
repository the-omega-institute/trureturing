# Total [1,2]-domination in four-regular graphs

## Abstract

An eleven-vertex graph refutes Lv and Wu's fourth-degree total [1,2]-domination conjecture.

**Definition 1.1 (Selected open neighbors).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.selectedNeighbors`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.selectedNeighbors` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

Intersect the chosen finite vertex set S with the open neighborhood of x.

**Definition 1.2 (Total [1,2]-sets).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.IsTotalOneTwoSet`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.IsTotalOneTwoSet` (`✓ std3`).

*Citation.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

Every vertex, including each member of S, has one or two open neighbors in S.

**Theorem 1.3 (Ordered pair common-neighbor count).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.sum_commonNeighbor_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.sum_commonNeighbor_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

For a finite simple graph and a finite vertex set S, put r(x) equal to the number of selected open neighbors of x. The sum of common-neighbor cardinalities over ordered distinct pairs (p,q) in S equals the sum over all vertices x of r(x)(r(x)−1). Count triples (p,q,x) by the pair of selected vertices and by the common neighbor.

**Theorem 1.4 (Order bound with pairwise common neighbors).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.order_bound_of_commonNeighbors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.order_bound_of_commonNeighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

Let the finite graph be d-regular and admit a total [1,2]-set S. Suppose every two distinct members of S have a common open neighbor. With s=|S| and n=|V|, incidence counting gives the sum of r(x) as ds, while r(x) is one or two. The ordered-pair identity yields s(s−1)+2n ≤ 2ds. Completing the square gives 8n ≤ (2d+1)².

**Definition 1.5 (Conjecture 2).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.claim` (`✓ std3`).

*Citation.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

For any 4-regular graph G of order n, the total [1,2]-domination number is less than n (arXiv:1503.04939v1, §5, p. 15). The universal claim ranges over every finite simple graph, represented up to relabeling on Fin n. It requires a finite set S of cardinality less than n satisfying the total-set predicate. The source assigns +∞ when no such set exists.

**Definition 1.6 (Eleven-vertex graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

Use vertices u,v,c₁,c₂,c₃,a₁,a₂,a₃,b₁,b₂,b₃. The edges are uv, ucᵢ, vcᵢ, cᵢaᵢ, cᵢbᵢ, aᵢbᵢ, and all edges within each of the a and b triples. The adjacency rows define a symmetric, loopless graph.

**Theorem 1.7 (Degree four).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_regular`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_regular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

The open neighbor finset at every vertex has cardinality four. The finite calculation verifies all eleven rows.

**Theorem 1.8 (Common open neighbor for every distinct pair).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_commonNeighbors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_commonNeighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

Each pair of distinct vertices has a common open neighbor, a finite kernel-checked fact. It also gives connectivity by a walk of length two between distinct vertices.

**Theorem 1.9 (No total [1,2]-set).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_no_totalOneTwoSet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_no_totalOneTwoSet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

Any total [1,2]-set on the eleven-vertex graph would satisfy the order bound with d=4. This yields 88 ≤ 81, a contradiction. The exclusion applies to every vertex set, including the entire vertex set.

**Theorem 1.10 (Conjecture 2 is false).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/lv-wu-2015-total-domination-conjecture-2` (refuted) by `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lv-wu-2015-total-domination-conjecture-2","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Xuezheng Lv, Baoyindureng Wu (2018). *Total [1,2]-domination in graphs*. DOI: [10.1007/s10255-018-0792-4](https://doi.org/10.1007/s10255-018-0792-4). URL: <https://arxiv.org/abs/1503.04939>.

*Commentary.*

The literal negation of the universal claim follows by instantiating it at the connected four-regular graph on eleven vertices. Its total [1,2]-domination number is +∞ under the source's convention.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.IsTotalOneTwoSet`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_commonNeighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_no_totalOneTwoSet`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.counterexample_regular`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.order_bound_of_commonNeighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.selectedNeighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.sum_commonNeighbor_card`
