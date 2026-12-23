# Least cycle lengths for three-node ornaments

## Abstract

The minimum lengths for a three-node ornament with one, two or three directed cycles are twelve, six and four.

**Theorem 1.1 (Minimum common cycle lengths with three attachment nodes).**

$$\operatorname{IsLeast}\left(\operatorname{ThreeNodeLengths}\left(1\right), 12\right) \land \left(\operatorname{IsLeast}\left(\operatorname{ThreeNodeLengths}\left(2\right), 6\right) \land \operatorname{IsLeast}\left(\operatorname{ThreeNodeLengths}\left(3\right), 4\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.threeNode_minimum_lengths` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-three-node-ornaments` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.threeNode_minimum_lengths`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-three-node-ornaments","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.threeNode_minimum_lengths","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Question 1.10 asks for the least length of p disjoint directed cycles forming an s-node ornament. This statement takes s equal to three under the unshifted weighted sum of Definitions 1.4 and 1.5. The set ThreeNodeLengths(p) contains the common lengths of such an ornament over some base order.

For a base of order n, an offset labels a cycle vertex by n plus that offset. At each vertex the predecessor offset minus the successor offset is the internal weight. Its magnitude is the base label. Positive weight sends an arc to that base node, and negative weight receives an arc from it. Each of the three base labels has equal shifted-label sums on the two sides.

Every magnitude group needs at least three vertices, since a group with one on each side would repeat a label. The total internal weight is zero along each cycle. Together with equality of the shifted-label sums, these constraints force any candidate of size at most eleven to have exactly eleven vertices and base order four. Its magnitudes are either 1, 2, 3 or 1, 3, 4 and its group sizes are 3, 3 and 5. A complete finite check excludes both magnitude sets for the remaining single cycle. Thus there are at least twelve ornament vertices.

The one-cycle offsets in cyclic order are (1, 2, 3, 5, 8, 10, 11, 12, 6, 9, 4, 7). The two cycles use (1, 3, 5, 6, 4, 2) and (7, 8, 10, 12, 11, 9). The three cycles use (1, 3, 2, 4), (5, 10, 7, 12) and (8, 6, 11, 9). For each active magnitude, the two signs have equal counts and sums. The witnesses therefore balance on every base order at least five, four and three, respectively.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.threeNode_minimum_lengths`
