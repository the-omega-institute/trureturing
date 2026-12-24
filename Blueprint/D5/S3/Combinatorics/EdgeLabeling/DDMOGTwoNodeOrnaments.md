# Minimum lengths and the pentagon count for two-node cycle ornaments

## Abstract

The least common cycle length for every positive cycle count and the least pentagon count with two attachment nodes.

**Theorem 1.1 (Minimum common cycle length with two attachment nodes).**

$$\forall p \in Nat,\; 0 < p \Rightarrow \operatorname{IsLeast}\left(\operatorname{TwoNodeLengths}\left(p\right), \operatorname{ite}\left(p = 1, 8, \operatorname{ite}\left(4 \mid p \lor \left(\operatorname{Odd}\left(p\right) \land 5 \le p\right), 3, 4\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_minimum_lengths` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-two-node-ornaments` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_minimum_lengths`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-two-node-ornaments","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_minimum_lengths","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

TwoNodeLengths(p) contains the feasible common lengths of p disjoint directed cycles attached to exactly two distinct base vertices by the unshifted weighted sum of Definitions 1.4 and 1.5. The base ranges over all finite oriented graphs with a DDM labeling. Its original arcs and labels are retained, and the cycle vertices use the consecutive new labels.

At each cycle vertex the predecessor label minus the successor label gives the internal weight. A positive weight sends an arc to the base vertex labeled by its magnitude, and a negative weight receives an arc from that vertex. Feasibility requires two distinct magnitudes in range and equality of the signed label sums at each. The same correspondence applies to every base labeling and realizes the witnesses on edgeless labeled bases.

The paragraph following Question 1.10 gives the minimum length three for four cycles and two attachment nodes via Theorem 1.6. Theorem 2.4 and Figure 5 attain length eight for a single cycle at every base order n ≥ 4 with the same cyclic label pattern used here up to reversal. Example 2.2 attains length four for two cycles using attachment labels {1, 3}. The classification proves optimality for one and two cycles and gives the exact minimum for every remaining positive count beyond these three cases.

Each magnitude group contains at least three vertices. Parity excludes six vertices and triangles when p is two modulo four. With seven vertices there must be groups of sizes three and four. The four-vertex group has two vertices of each sign, since a singleton cannot balance three distinct labels. The three-vertex group then contributes a nonzero total internal weight, contradicting the sum of the cycle weights.

Every triangle uses an arithmetic progression of step a, with the larger magnitude 2a at the midpoint. For three triangles the one-based midpoint offsets sum to 15. Signed balance would force a midpoint offset m with 2m equal to the base order plus 15. The midpoint plus a is at most 9, and the base order is at least 2a. These bounds are incompatible.

An octagon balances at base order four. The repository's quadrilateral pair balances at base order two with attachment labels {1, 2}. It admits any number of shifted single quadrilaterals with cyclic label offsets (1,3,2,4), the j = 1 specialization of Table 3 and Corollary 2.6 of arXiv:2611.10196v1. Each shifted quadrilateral attaches at label 1. <https://arxiv.org/html/2611.10196v1#S2.T3> <https://arxiv.org/html/2611.10196v1#S2.Thmtheorem6>

The four-triangle block uses consecutive triples with orientations F,R,R,F (forward, reverse, reverse, forward in label order). It is the L = 3 specialization of Aceska–Lort–Ripperger, arXiv:2606.16001v1, Case s = 2. The proof repeats it at base order two or appends it to the five- and seven-triangle seeds at base orders ten and twenty-five, respectively. Appended blocks preserve the two magnitudes and have equal positive and negative counts and offset sums at each magnitude. <https://arxiv.org/html/2606.16001v1#S3.SS1.SSS1>

**Theorem 1.2 (Question 1.9 at L = 5 and s = 2).**

$$\operatorname{IsLeast}\left(\{p \in \mathbb{N} \mid 5 \in \operatorname{TwoNodeLengths}\left(p\right)\}, 3\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_pentagon_minimum_count` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-two-node-pentagon-count` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_pentagon_minimum_count`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-two-node-pentagon-count","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_pentagon_minimum_count","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Fix the cycle length at five and the number of attachment nodes at two. A count p is feasible, meaning 5 ∈ TwoNodeLengths(p), if some finite oriented DDM base with its specified consecutive DDM labeling admits the ornament. The p disjoint directed pentagons use the labels n+1 through n+5p, where n is the base order. The join is the unshifted weighted sum of Definitions 1.4 and 1.5. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9>

Each of the two internal-weight magnitudes needs at least three vertices to balance distinct positive labels on the two sign sides. This excludes zero and one pentagon. Two pentagons have total label sum 10n+55, which is odd. Balance at both magnitudes makes that total even.

The minimum is attained on the edgeless base labeled 1 and 2. In directed order the cycle labels are (3,7,4,5,6), (8,12,9,10,11), and (16,15,14,17,13). The positive and negative label sums agree at each magnitude, with sum 30 at magnitude 1 and 45 at magnitude 2.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_minimum_lengths`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments.twoNode_pentagon_minimum_count`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification](DDMOGThreeNodeOrnaments/Classification.md)
