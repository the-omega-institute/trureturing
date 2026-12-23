# Minimum lengths for five-node cycle ornaments

## Abstract

The minimum common length for at least six directed cycles with five attachment nodes is three or four.

**Theorem 1.1 (Minimum lengths for six or more directed cycles).**

$$\forall p \in Nat,\; 6 \le p \Rightarrow \left(\operatorname{IsLeast}\left(\operatorname{FiveNodeLengths}\left(p\right), \operatorname{ite}\left(\operatorname{mod}\left(p, 4\right) = 2, 4, 3\right)\right) \land \left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{ite}\left(\operatorname{mod}\left(p, 4\right) = 0 \lor \operatorname{mod}\left(p, 4\right) = 2, 5 \le \operatorname{Fintype}.\operatorname{card}\left(V\right), \operatorname{Fintype}.\operatorname{card}\left(V\right) = \operatorname{ite}\left(\operatorname{mod}\left(p, 4\right) = 3, 7, 6\right)\right) \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(p, \operatorname{ite}\left(\operatorname{mod}\left(p, 4\right) = 2, 4, 3\right)\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(5, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(p, \operatorname{ite}\left(\operatorname{mod}\left(p, 4\right) = 2, 4, 3\right)\right), h\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies.fiveNode_minimum_lengths_ge_six` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-five-node-six-or-more` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies.fiveNode_minimum_lengths_ge_six`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-five-node-six-or-more","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies.fiveNode_minimum_lengths_ge_six","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Take the five-attachment case of Question 1.10 with p at least six. FiveNodeLengths(p) ranges over all finite oriented DDM bases G with a specified consecutive DDM labeling g. For a base of order n, label the p disjoint directed cycles of common length L at least three bijectively by n+1 through n+pL. The unshifted weighted sum must retain the labelings and original arcs, be oriented and DDM, and have exactly five distinct base vertices incident to cross arcs. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

A cycle vertex has internal weight equal to its predecessor label minus its successor label. Its magnitude gives the label of the base vertex to which it attaches, and its sign determines the direction of the cross arc. At each magnitude the labels in the two sign classes must have equal sums. Hence the total of all cycle labels is even. For triangles with p congruent to two modulo four there are 3p labels, whose total is odd at every base order.

The six-square seed uses cyclic offset rows (1,2,6,7), (4,9,8,13), (11,15,14,18), (3,10,5,12), (16,19,17,20) and (21,23,22,24). The two opposite-vertex gaps in each square have the same magnitude. The eight-triangle seed uses (1,2,4), (3,6,5), (7,10,8), (9,11,12), (13,14,18), (15,20,16), (17,22,21) and (19,23,24). Each uses magnitudes 1 through 5, with equal counts and equal offset sums in the two sign classes at each magnitude. A uniform label shift preserves these equalities, so both seeds balance at every base order at least five.

At base order seven the seven-triangle rows are (1,2,3), (4,5,8), (6,10,11), (7,12,9), (13,17,14), (15,20,19) and (16,18,21). At base order six the nine-triangle rows are (1,2,4), (3,6,8), (5,10,7), (9,13,14), (11,16,12), (15,19,18), (17,20,21), (22,25,26) and (23,27,24). To obtain the cycle labels, add the base order to each offset. Both labelings balance on magnitudes 1 through 5.

Append consecutive translated copies of a balanced single square using magnitude 1 to reach every square count of at least six. For triangles, append a balanced block of four triangles using magnitudes 1, 2 and 3. Both appended blocks have equal sign counts and offset sums at each of their magnitudes, so they balance at their translated positions. Their supports lie within the seed support. The triangle seeds therefore extend to every p at least six in their respective residue classes, preserving the same five attachments.

At every stated attaining order the same cycle rows work on every oriented DDM base with its given labeling. In particular, take an edgeless base labeled from one through its order. Order five suffices for residues zero and two, order seven for residue three, and order six for residue one.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies.fiveNode_minimum_lengths_ge_six`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification](DDMOGThreeNodeOrnaments/Classification.md)
