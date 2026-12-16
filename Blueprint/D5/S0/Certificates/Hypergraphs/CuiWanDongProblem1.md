# A counterexample to Cui–Wan–Dong Problem 1

## Abstract

An expanded theta hypergraph has Berge girth four and its DP and ordinary coloring counts agree for every k ≥ 2.

**Definition 1.1 (The published universal assertion).**

$$\forall H : Hypergraph, \operatorname{Even}\left(\operatorname{girth}\left(H\right)\right) \implies \exists N : \mathbb{N}, 0 < N \land (\forall k \ge N, \operatorname{dpCard}\left(H, k\right) < \operatorname{properCard}\left(H, k\right))$$

*Formalization.* `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1Claim` (`✓ std3`).

*Citation.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

Problem 1, p. 2, asks whether every hypergraph of finite even girth has strictly fewer DP colorings than ordinary colorings for all integers k above a positive threshold depending on that hypergraph. The domain family of forbidden maps is read as a subset of the hyperedge set, in accordance with the edge-deletion rule and the natural cover in §2.2. The cycle convention requires at least two distinct vertices and two distinct edges, with cyclic incidence. With only the displayed incidence condition, the two positions coincide at length one. The Berge-cycle convention excludes that sequence.

**Theorem 1.2 (Girth of the expanded theta).**

$$\operatorname{girth}\left(expandedTheta\right) = 4$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta_girth_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

Use paths s–u–t, s–v–t and s–w–z–t. Each edge on a short path gains its own private leaf. The length-four witness runs through s, u, t, v in that order. Checking intersections of distinct edge pairs excludes length two. Checking pairwise distinct edges and distinct intersection vertices for three consecutive incidences excludes length three. A vertex bijection and an edge bijection identify all seven supports with the supports in the counting proof.

**Theorem 1.3 (The natural cover minimizes the count).**

$$\forall k \ge 2, \operatorname{dpCard}\left(expandedTheta, k\right) = \operatorname{properCard}\left(expandedTheta, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta_dp_eq_proper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

On each edge, fix an anchor coordinate. The forbidden tuples induce partial bijections from the occupied anchor colors to the occupied colors at each coordinate. Extend these by bijections of complements to get a perfect matching. Adding forbidden tuples can only decrease the allowed count.

For fixed starting and terminal colors, the two short paths have extension counts a+δ(u,y) and a+δ(v,y), where a=k³−2k. The long path has b−δ(w,y), where b=k²−3k+3. Here y is the terminal color, u, v and w are the images of the starting color under the respective path permutations, and δ is the equality indicator. The disjoint interiors give the product of these factors. Summing over y gives b(ka²+2a+δ(u,v))−(a+δ(u,w))(a+δ(v,w)). For k ≥ 2, a≥0 and b≤a+1 imply by case analysis on the equalities of u, v and w that coincidence attains the minimum in each row.

The natural cover has identity transports and attains that coincidence in every row. Its forbidden partial maps are exactly the constant maps on each edge. The cover and coloring bijections use the checked supports and the one-based to zero-based palette equivalence. They preserve allowance and carry the paper's natural cover to the natural cover used in the count.

**Theorem 1.4 (Refutation of Problem 1).**

$$\neg problem1Claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ruiyi Cui, Liangxia Wan, Fengming Dong (2026). *DP color functions versus chromatic polynomials for hypergraphs (I)*. URL: <https://arxiv.org/abs/2602.06747v1>.

*Commentary.*

Apply the proposed universal assertion to the expanded theta and its even girth four. For any threshold N it gives, choose k=max(N,2). The verified equality at that k contradicts strict inequality.

## References

- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta_dp_eq_proper`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.expandedTheta_girth_four`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1Claim`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1_refutation`
