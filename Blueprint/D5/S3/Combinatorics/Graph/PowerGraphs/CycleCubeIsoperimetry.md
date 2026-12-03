# Edge isoperimetry in the cube of a cycle

## Abstract

The exact induced edge maximum and equality cases in the interior size range of a cycle cube.

Vasilev asks for all maximizers after Theorem 1 on printed page 79. The restriction here fixes the power at three and the size range at 4 ≤ k ≤ n−4 with n ≥ 8.

**Definition 1.1 (Induced edge count).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 8\right)\right), (\operatorname{edgeCount}\left(U\right) = \operatorname{card}\left(\operatorname{edges}\left(\operatorname{induce}\left(\left(C_{m + 8}\right)^{3}, U\right)\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.edgeCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The cube joins distinct vertices at shortest-walk distance at most three. Edges are undirected.

**Definition 1.2 (Antipodal transversal).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 8\right)\right), (\operatorname{IsAntipodalTransversal}\left(U\right) \Leftrightarrow \left(m = 0 \land \forall x : \operatorname{Fin}\left(m + 8\right), (x \in U \Leftrightarrow \left(\neg x + 4 \in U\right))\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.IsAntipodalTransversal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

At length eight, adding four gives the other vertex of each antipodal pair.

**Theorem 1.3 (Uniform bound and equality cases).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 8\right)\right), (4 \le \operatorname{card}\left(U\right) \Rightarrow \left(\operatorname{card}\left(U\right) \le m + 8 - 4 \Rightarrow \left(\operatorname{edgeCount}\left(U\right) \le 3 \cdot \operatorname{card}\left(U\right) - 6 \land \left(\operatorname{edgeCount}\left(U\right) = 3 \cdot \operatorname{card}\left(U\right) - 6 \Leftrightarrow \left(\left(0 < m \land \operatorname{IsInterval}\left(U\right)\right) \lor \operatorname{IsAntipodalTransversal}\left(U\right)\right)\right)\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.classification` (`✓ std3`). ∎

*Resolves.* `Problems/vasilev-2026-cycle-cube-interior-maximizers` (proved) by `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.classification` and `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.attains_bound`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilev-2026-cycle-cube-interior-maximizers","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.classification","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilev-2026-cycle-cube-interior-maximizers","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.attains_bound","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Unique forward starts of steps one through three give the induced edge count. For the cyclic membership word, let b count the transitions 01, T the runs of length at least three, and L the boundaries between runs both of length at least two. Splitting counts according to the next or previous bit gives 3k−e(U) = 2b+T+L. One rise gives an interval with deficit six, two rises force deficit at least seven, and three rises at deficit six force length eight. Four or more rises force deficit at least eight. On eight vertices the only nonedges are antipodal pairs, so a four-set attains six edges exactly when it chooses one vertex from each antipodal pair.

**Theorem 1.4 (Attainment at every admissible size).**

$$\forall m : \mathbb{N}, (\forall k : \mathbb{N}, (4 \le k \Rightarrow \left(k \le m + 8 - 4 \Rightarrow \exists U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 8\right)\right), (\operatorname{card}\left(U\right) = k \land \operatorname{edgeCount}\left(U\right) = 3 \cdot k - 6)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.attains_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The interval with vertices 0 through k−1 attains the bound, including at length eight.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.IsAntipodalTransversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.attains_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.edgeCount`
- Dependency: [D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry](CycleSquareIsoperimetry.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/MatchingCliqueCycle](../Walks/MatchingCliqueCycle.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation](../ZeroForcing/GridPowerZeroForcingRefutation.md)
