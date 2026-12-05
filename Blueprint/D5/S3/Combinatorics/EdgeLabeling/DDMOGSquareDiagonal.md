# Square ornaments and equal cycle and attachment counts

## Abstract

Square ornaments and the minimum cycle length when the counts are equal.

**Theorem 1.1 (Square ornaments and the equal-count minimum).**

$$\forall s \in Nat,\; 0 < s \Rightarrow \left(\left(\forall p \in Nat,\; \left(\exists V \in Type,\; \exists inst \in \operatorname{Fintype}\left(V\right),\; \exists G \in \operatorname{Digraph}\left(V\right),\; \exists g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(G, g\right) \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(p, 4\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(s, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(p, 4\right), h\right)\right)\right)\right) \Leftrightarrow s \le p\right) \land \left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\left(\forall p \in Nat,\; s \le p \Rightarrow \left(2 \cdot s - 1 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(p, 4\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(s, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(p, 4\right), h\right)\right)\right)\right) \land \left(\forall L \in Nat,\; \left(3 \le L \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(s, L\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(s, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(s, L\right), h\right)\right)\right) \Rightarrow 4 \le L\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal.square_ornaments_and_diagonal` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-square-diagonal` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal.square_ornaments_and_diagonal`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-square-diagonal","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal.square_ornaments_and_diagonal","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

For Question 1.9 at length four, the minimum number of cycles is s. For Question 1.10 with p = s, the minimum common length is four. The base is finite and oriented and has a specified consecutive DDM labeling. The ornament consists of p disjoint directed cycles labeled consecutively after the base. The unshifted weighted sum must be oriented and DDM, with exactly s distinct base vertices incident to cross arcs. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

The internal weight is the predecessor label minus the successor label. At each active magnitude the positive and negative sides have equal label sums. The labels are positive and distinct, so every active class has at least three vertices. Opposite square positions reverse the weight and give equal sign counts. Each square class therefore needs at least four vertices, giving s at most p.

For the first s rows use the cyclic offsets (i, i + 2s, j, j + 2s), where i runs from 1 through s and j = 2s + 1 - i. The four columns cover disjoint intervals, reversing the order in the last two columns. Each row has signed weights (a, -a, -a, a) with a = j - i, and its two sign sums agree. The active magnitudes are the odd numbers from 1 through 2s - 1. Append consecutive four-offset blocks in cyclic order (t + 1, t + 3, t + 2, t + 4). These blocks are balanced and contribute only magnitude one. Adding the base order to all offsets preserves the row balances. Every base of order at least 2s - 1 works, including the consecutively labeled edgeless base of that order.

With s triangles and s attachment vertices, the 3s labels must split into s balanced triples. In each triple the singleton sign side has the sum of the two labels on the other side. The sum of all labels therefore equals twice the sum of the s distinct singleton labels. That is impossible even with the s largest labels, since the base order is at least s.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal.square_ornaments_and_diagonal`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles](DDMOGFiveNodeFourCycles.md)
