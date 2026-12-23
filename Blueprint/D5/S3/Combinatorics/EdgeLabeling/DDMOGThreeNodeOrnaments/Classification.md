# Minimum lengths for three-node cycle ornaments

## Abstract

For at least four directed cycles, the minimum common length with three attachment nodes is three or four.

**Theorem 1.1 (Minimum lengths for four or more directed cycles).**

$$\forall p \in Nat,\; 4 \le p \Rightarrow \operatorname{IsLeast}\left(\operatorname{ThreeNodeLengths}\left(p\right), \operatorname{ite}\left(4 \mid p \lor \left(\operatorname{Odd}\left(p\right) \land 7 \le p\right), 3, 4\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification.threeNode_minimum_lengths_ge_four` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-three-node-four-or-more` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification.threeNode_minimum_lengths_ge_four`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-three-node-four-or-more","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification.threeNode_minimum_lengths_ge_four","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The set ThreeNodeLengths(p) contains the feasible common lengths for p directed cycles under the unshifted weighted sum with exactly three attachments. The result covers every p at least four. The minimum is three for a multiple of four or an odd p at least seven, and four otherwise.

The four-triangle block uses magnitudes 1, 2 and 3. For each magnitude both the signed counts and signed offset sums vanish. Appending a shifted copy preserves balance and adds four cycles. Triangle constructions at seven and nine cover the two odd residue classes. Four-cycle blocks supply the upper bound four for five or more cycles.

The sum of all ornament labels must be even. For triangles and p congruent to two modulo four, the sum is odd at every base order. A complete finite check excludes five triangles, including the possibilities with unequal numbers of labels of each sign.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification.threeNode_minimum_lengths_ge_four`
