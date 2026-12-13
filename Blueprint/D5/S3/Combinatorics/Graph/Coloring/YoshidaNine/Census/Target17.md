# Ramsey numbers of the graph F??^O

## Abstract

The six-edge census graph F??^O has ordinary and target Ramsey numbers nine.

**Theorem 1.1 (Exact forcing orders for F??^O).**

$$\operatorname{R}\left(G\right) = 9 \land \operatorname{TR}\left(G\right) = 9$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target17.exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by F??^O. The witnesses use the isomorphic labeling F?BDo. A checked vertex permutation matches all adjacencies and transfers both forcing predicates to G.

Normalize the first eight vertices of an arbitrary nine-vertex coloring using the 6,178 representatives up to vertex relabeling and color exchange. Lift this normalization by fixing the ninth vertex. At 6,177 roots the assignment selects from 1,175 checked chains on eight vertices. At the other 1 root, check all 256 colorings of the incident edges per root. The 256 assignments there select from 8 checked chains on nine vertices.

The eight-vertex coloring with red graph G?~vf_ avoids G in both colors. The backtracking check exhausts injective placements in each color. Restricting the avoider rules out both forcing predicates at every smaller positive order.

Certificate source https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7673430300

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target17.exact`
