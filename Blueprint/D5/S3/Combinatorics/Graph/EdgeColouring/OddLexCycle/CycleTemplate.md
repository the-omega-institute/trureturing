# Four colors on an odd cycle

## Abstract

A four-color sequence gives a proper total coloring at every odd cycle length at least three.

**Theorem 1.1 (The vertex, edge, and missing colors).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.template_colors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.template_colors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

For n = 2k+3, label the colors one through four. The vertex sequence is (2,4,1,(2,1)^k), the forward-edge sequence is (1,2,3,(4,3)^k), and the missing-color sequence is (4,3,4,(1,2)^k). Subtract one from each label to obtain its Fin 4 value. At each index the two incident edge colors and vertex color are distinct, and the missing color is their unique complement.

**Definition 1.2 (The total coloring on the cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.oddCycleTotal`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.oddCycleTotal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

This proper total coloring uses the same sequences for k = 0 and for k > 0.

**Theorem 1.3 (Distinguishing neighbors in the cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.oddCycleTotal_avd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.oddCycleTotal_avd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

When k > 0, each pair of consecutive missing colors differs, including at the wrap from the last index to the first. This proves AVD at all odd lengths at least five.

**Theorem 1.4 (The lower bound from a maximum-degree fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.lex_cycle_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.lex_cycle_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

For every nonempty finite base and every n ≥ 3, each vertex over a maximum-degree base vertex has degree nΔ(G)+2. A cycle edge joins two such vertices. With at most nΔ(G)+3 colors both sets would exhaust the same palette, so at least nΔ(G)+4 are needed.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.lex_cycle_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.oddCycleTotal`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.oddCycleTotal_avd`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.template_colors`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations](Foundations.md)
