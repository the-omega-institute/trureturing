# Edge isoperimetry in the fourth power of a cycle

## Abstract

The exact induced-edge maximum and its equality cases in the fourth power of a cycle.

Vasilev asks for the classification of maximizers after Theorem 1 on printed page 79. Here the power is four, the length is at least ten and both colors occupy at least five vertices.

**Definition 1.1 (Induced edge count).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 8\right)\right), (\operatorname{edgeCount}\left(U\right) = \operatorname{card}\left(\operatorname{edges}\left(\operatorname{induce}\left(\left(C_{m + 8}\right)^{4}, U\right)\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.edgeCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The fourth power joins distinct vertices at cycle distance at most four. Edges are counted without orientation.

**Definition 1.2 (Antipodal transversal).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 8\right)\right), (\operatorname{IsAntipodalTransversal}\left(U\right) \Leftrightarrow \left(m = 2 \land \forall x : \operatorname{Fin}\left(m + 8\right), (x \in U \Leftrightarrow \left(\neg x + 5 \in U\right))\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.IsAntipodalTransversal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

At length ten, the shift by five exchanges the two vertices of each antipodal pair.

**Theorem 1.3 (The upper bound and equality cases).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 8\right)\right), (5 \le \operatorname{card}\left(U\right) \Rightarrow \left(\operatorname{card}\left(U\right) \le m + 8 - 5 \Rightarrow \left(\operatorname{edgeCount}\left(U\right) \le 4 \cdot \operatorname{card}\left(U\right) - 10 \land \left(\operatorname{edgeCount}\left(U\right) = 4 \cdot \operatorname{card}\left(U\right) - 10 \Leftrightarrow \left(\left(11 \le m + 8 \land \operatorname{IsInterval}\left(U\right)\right) \lor \operatorname{IsAntipodalTransversal}\left(U\right)\right)\right)\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.classification` (`✓ std3`). ∎

*Resolves.* `Problems/vasilev-2026-cycle-fourth-interior-maximizers` (proved) by `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.classification` and `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.attains_bound`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilev-2026-cycle-fourth-interior-maximizers","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.classification","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilev-2026-cycle-fourth-interior-maximizers","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.attains_bound","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

For each selected vertex, its four preceding positions give four candidates. The selected predecessors count induced edges once and the unselected predecessors contribute to the deficit. At lengths at least eleven, a noninterval has at least two zero-to-one transitions, so the cyclic certificate forces deficit at least eleven. An interval has deficit ten. At length ten, the only nonedges join antipodal pairs, so a five-set has ten edges precisely when it meets each antipodal pair once.

**Theorem 1.4 (Attainment at every admissible size).**

$$\forall m : \mathbb{N}, (\forall k : \mathbb{N}, (5 \le k \Rightarrow \left(k \le m + 8 - 5 \Rightarrow \exists U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 8\right)\right), (\operatorname{card}\left(U\right) = k \land \operatorname{edgeCount}\left(U\right) = 4 \cdot k - 10)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.attains_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The initial interval of the given size attains the bound, including at length ten.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.IsAntipodalTransversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.attains_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.edgeCount`
- Dependency: [D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry](CycleCubeIsoperimetry.md)
- Dependency: [D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate](CycleFourthCertificate.md)
- Dependency: [D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry](CycleSquareIsoperimetry.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation](../ZeroForcing/GridPowerZeroForcingRefutation.md)
