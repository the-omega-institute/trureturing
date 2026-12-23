# Minimum length for three-cycle five-node ornaments

## Abstract

Three directed cycles have attained minimum common length seven with five attachment nodes.

**Theorem 1.1 (Three directed cycles with five attachment nodes).**

$$\operatorname{IsLeast}\left(\operatorname{fiveNodeLengths}\left(3\right), 7\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-five-node-three-cycles` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-five-node-three-cycles","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the p = 3, s = 5 case of Question 1.10 in arXiv:2611.10196v1. A common length L at least three is feasible exactly when there exist a finite oriented DDM base of order n with its specified consecutive DDM labeling and a bijective labeling of three vertex-disjoint directed cycles of length L by n+1 through n+3L such that the unshifted weighted sum is defined, retains the internal arcs and both labelings, is oriented, and has a combined DDM labeling with exactly five distinct base vertices incident to cross arcs. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

For any feasible witness, the graph correspondence gives five distinct positive internal-weight magnitudes in 1 through n, so n is at least five. At each magnitude the positive and negative label sums agree. Each class contains at least three vertices because its labels are positive and distinct. Thus 3L is at least 15. The fifteen-label obstruction excludes L = 5 for every n at least five. Balance also requires the total ornament label sum to be even. At L = 6 this sum is 18n+171, which is odd.

On the edgeless base labeled 1 through 5, use the cyclic label rows (6,7,9,12,11,8,10), (13,25,14,21,16,18,20), and (15,26,19,22,24,17,23). They use 6 through 26 exactly once. Subtracting each successor label from its predecessor label gives magnitudes 1 through 5, with equal sums on the positive and negative sides at each magnitude. A positive internal weight sends an arc to the base vertex labeled by its magnitude, and a negative internal weight receives an arc from that vertex. The weighted-sum correspondence provides the oriented DDM join with all five attachment vertices used.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies](DDMOGFiveNodeFamilies.md)
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles](DDMOGFiveNodeFiveCycles.md)
