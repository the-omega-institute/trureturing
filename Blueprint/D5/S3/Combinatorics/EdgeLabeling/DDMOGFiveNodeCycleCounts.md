# Minimum cycle counts for five-node ornaments

## Abstract

Five-node ornaments of common lengths three, four and five need at least seven, five and four cycles, respectively.

**Theorem 1.1 (Least counts of triangles, squares and pentagons).**

$$\forall L \in Nat,\; 3 \le L \Rightarrow \left(L \le 5 \Rightarrow \operatorname{IsLeast}\left(\operatorname{fiveNodeCycleCounts}\left(L\right), \operatorname{ite}\left(L = 3, 7, \operatorname{ite}\left(L = 4, 5, 4\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts.fiveNode_minimum_cycle_counts` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-five-node-cycle-counts` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts.fiveNode_minimum_cycle_counts`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-five-node-cycle-counts","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts.fiveNode_minimum_cycle_counts","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Question 1.9 fixes the common directed-cycle length L and the attachment count. The set fiveNodeCycleCounts(L) consists of counts p for which some finite oriented DDM base G of order n with a specified consecutive DDM labeling admits the ornament. The labels on the p disjoint directed L-cycles biject onto n+1 through n+pL. The unshifted weighted sum keeps both original arc sets and labelings, is oriented and DDM, and has cross arcs at exactly five distinct base vertices. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9>

The internal weight is the predecessor label minus the successor label. At each of the five positive magnitudes, the two sign sides have equal label sums. The magnitudes lie in 1 through n, so n is at least five. Distinct positive labels force at least three vertices per class, giving pL at least 15. At equality every class has one singleton side. The sum of all labels is twice the sum of those five distinct singleton labels, at most 2(5n+65). But the total is 15n+120, which exceeds 10n+130 for n at least five. This rules out five triangles and three pentagons by the same bound.

Six triangles use 18 consecutive labels whose sum is 18n+171, an odd number. Summing the balanced sign sides gives an even total, so triangles require at least seven cycles. Pentagons require at least four because pL exceeds 15.

In every directed square, moving two positions swaps the predecessor and successor and changes the sign of the weight. This involution gives equal sign counts at each magnitude. Every balanced class has at least four vertices, so squares need at least twenty labels and at least five cycles.

Seven triangles attain the bound on the consecutively labeled edgeless base of order seven. Five squares and four pentagons attain their bounds on the consecutively labeled edgeless base of order five. [Seven triangles](DDMOGFiveNodeFamilies.md) · [Five squares](DDMOGFiveNodeFiveCycles.md) · [Four pentagons](DDMOGFiveNodeFourCycles.md)

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeCycleCounts.fiveNode_minimum_cycle_counts`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies](DDMOGFiveNodeFamilies.md)
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles](DDMOGFiveNodeFiveCycles.md)
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles](DDMOGFiveNodeFourCycles.md)
