# Exact AVD total coloring thresholds for odd-cycle fibers

## Abstract

The minimum is nΔ(G)+4 when the base has an edge, five for an edgeless triangle product, and four for an edgeless product with larger odd cycles.

**Theorem 1.1 (Maximum degree of the cycle product).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_cycle_maxDegree_of_three_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_cycle_maxDegree_of_three_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

For a nonempty finite simple base G and n ≥ 3, the product maximum degree is nΔ(G)+2. Internal neighbors contribute two and external neighbors contribute n per base neighbor.

**Theorem 1.2 (Exact palette thresholds).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_odd_cycle_registered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_odd_cycle_registered` (`✓ std3`). ∎

*Resolves.* `Problems/banerjee-geetha-somasundaram-2026-odd-lexicographic-cycle` (proved) by `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_odd_cycle_registered`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"banerjee-geetha-somasundaram-2026-odd-lexicographic-cycle","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_odd_cycle_registered","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

Let G be a nonempty finite simple bipartite graph. For every odd n ≥ 3 and every natural q, its product G ◦ C_n admits an AVD total coloring with palette Fin q exactly when q is at least the following threshold. It is nΔ(G)+4 = Δ(G ◦ C_n)+2 if G has an edge, five for an edgeless base and n = 3, and four for an edgeless base and odd n ≥ 5.

The edgeless product is a disjoint union of cycle fibers. Restricting to one fiber and repeating a coloring in every fiber preserve the color sets. At n = 3 the three edge colors are distinct. At most one vertex color can lie outside them with a four-color palette. At least two vertices therefore have the same incident color set, consisting of all three edge colors. A five-color witness has vertex colors (4,5,1) and forward-edge colors (1,2,3). The four-color cycle template attains the lower bound for every larger odd n.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_cycle_maxDegree_of_three_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Threshold.lex_odd_cycle_registered`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/ProductColoring](ProductColoring.md)
