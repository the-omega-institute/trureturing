# Minimum lengths for four-node cycle ornaments

## Abstract

For five or more directed cycles, the minimum common length with four attachment nodes is three or four.

**Theorem 1.1 (Minimum lengths for five or more directed cycles).**

$$\forall p \in Nat,\; 5 \le p \Rightarrow \operatorname{IsLeast}\left(\operatorname{FourNodeLengths}\left(p\right), \operatorname{ite}\left(p = 5 \lor \operatorname{mod}\left(p, 4\right) = 2, 4, 3\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies.fourNode_minimum_lengths_ge_five` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-four-node-five-or-more` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies.fourNode_minimum_lengths_ge_five`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-four-node-five-or-more","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies.fourNode_minimum_lengths_ge_five","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Question 1.10 takes the minimum common length L of p disjoint directed cycles. Here p is at least five and exactly four base vertices are incident to the cycles. FourNodeLengths(p) ranges over all finite oriented DDM bases G with a specified consecutive DDM labeling g. For a base of order n the cycle vertices must be labeled bijectively by n+1 through n+pL, and the combined labeling on the unshifted weighted sum must be DDM. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

For a cycle vertex the internal weight is its predecessor label minus its successor label. These weights give the attachment magnitudes and the cross-arc directions. At each magnitude the labels of the positive and negative classes must sum equally. The sum of all ornament labels is therefore even. For triangles with p congruent to two modulo four it is odd at every base order.

For five triangles the possible magnitudes are 1 through 14. A complete enumeration chooses four magnitudes, partitions the fifteen offsets into triples by taking the least unused offset first, and tests both orientations of each triple. For each magnitude the balance equation is affine in the base order. If a signed count is nonzero it fixes the only possible order. If all signed counts vanish, the signed offset sums alone decide balance. Kernel reduction excludes all candidates.

Four quadrilaterals use all four magnitudes and may be extended by single quadrilaterals. To attain triangles at multiples of four, place the four-triangle block on magnitudes 1, 2 and 3 before a four-triangle block on magnitudes 2 and 4. The seven- and nine-triangle seeds balance at base orders seven and four, respectively. Appending copies of the first four-triangle block extends all three triangle families. Every appended block has zero signed counts and offset sums, so a uniform shift preserves its balance. At each attaining order the rows work for every labeled oriented DDM base, including the edgeless base.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies.fourNode_minimum_lengths_ge_five`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification](DDMOGThreeNodeOrnaments/Classification.md)
