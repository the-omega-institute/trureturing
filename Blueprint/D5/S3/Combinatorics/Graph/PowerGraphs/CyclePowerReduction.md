# Reduction to the odd base cycle

## Abstract

The strict induced-edge gap for nonintervals in powers of a cycle.

The deficit is the radius times the selected size minus the number of induced edges. In Vasilev's cycle-power problem, a noninterval with both colors large enough has strictly greater deficit than a cyclic interval of the same size.

**Theorem 1.1 (Both colors have the same deficit).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 2 \cdot s < n \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; s \cdot \operatorname{card}\left(U\right) - \operatorname{edgeCount}\left(n, s, U\right) = s \cdot \operatorname{card}\left(U^{c}\right) - \operatorname{edgeCount}\left(n, s, U^{c}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.deficit_compl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

When 2s < n each vertex has degree 2s. The deficit counts half of the edges crossing the cut, so it agrees for the two colors.

**Theorem 1.2 (The pair-count upper bound).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{edgeCount}\left(n, s, U\right) \le \operatorname{choose}\left(\operatorname{card}\left(U\right), 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.edgeCount_le_choose_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Induced edges are unordered pairs of distinct selected vertices.

**Theorem 1.3 (Equality in the pair-count bound).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{edgeCount}\left(n, s, U\right) = \operatorname{choose}\left(\operatorname{card}\left(U\right), 2\right) \Leftrightarrow \operatorname{IsClique}\left(\operatorname{metricPower}\left(n, s\right), \operatorname{toSet}\left(U\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.edgeCount_eq_choose_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Equality means that every pair of distinct selected vertices is adjacent. The expression toSet views the finset as a set of vertices.

**Theorem 1.4 (A noninterval loses at least one edge).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; 0 < s \Rightarrow \left(2 \cdot s + 3 \le n \Rightarrow \left(\forall U \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; s + 1 \le \operatorname{card}\left(U\right) \Rightarrow \left(s + 1 \le \operatorname{card}\left(U^{c}\right) \Rightarrow \left(\left(\neg \operatorname{IsCyclicInterval}\left(U\right)\right) \Rightarrow \operatorname{edgeCount}\left(n, s, U\right) \le s \cdot \operatorname{card}\left(U\right) - \operatorname{choose}\left(s + 1, 2\right) - 1\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.edgeCount_le_interval_bound_sub_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

At order above 2s+3, keep four points alternating in color and remove a surplus point while preserving at least s+1 in each color. Relabeling the survivors in order can only shorten cyclic distances. The opposite color keeps its size and all old edges. Deficit is half the cut count on both colors, so it cannot increase at deletion. At order 2s+3 the complement graph is an odd cycle with step s+1. A clique of size s+1 has one gap of three and all other gaps of two in step order. Two steps give one backward step in the original order, forcing an interval. The coloring at this order retains the alternating quadruple, with two points of each color. The smaller color class therefore fails to be an interval and has a strictly larger deficit.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.deficit_compl`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.edgeCount_eq_choose_two_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.edgeCount_le_choose_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.edgeCount_le_interval_bound_sub_one`
- Dependency: [D5/S3/Combinatorics/Graph/WellCoveredPowerCliqueProduct](../WellCoveredPowerCliqueProduct.md)
