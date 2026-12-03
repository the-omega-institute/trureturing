# Edge isoperimetry in the square of a cycle

## Abstract

The maximum induced edge count and all its equality cases in the interior size range of a cycle square.

Vasilev asks for all maximizers after Theorem 1 on printed page 79. Here the power is two, the length n is m+6, and the subset size k satisfies 3 ≤ k ≤ n−2. The classification at other powers and outside this size range remains outside the result.

**Definition 1.1 (Induced edge count).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (\operatorname{edgeCount}\left(U\right) = \operatorname{card}\left(\operatorname{edges}\left(\operatorname{induce}\left(\left(C_{m + 6}\right)^{2}, U\right)\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.edgeCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The cycle square joins two distinct vertices at shortest-walk distance at most two. The count uses the undirected edge set of the induced subgraph.

**Definition 1.2 (Cyclic interval).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (\operatorname{IsInterval}\left(U\right) \Leftrightarrow \exists a : \operatorname{Fin}\left(m + 6\right), (\forall i : \operatorname{Fin}\left(m + 6\right), (a + i \in U \Leftrightarrow \operatorname{val}\left(i\right) < \operatorname{card}\left(U\right)))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.IsInterval` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The representatives of the offsets start at zero. Addition in the vertex type wraps around the cycle.

**Definition 1.3 (Complement of a distance-two pair).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (\operatorname{IsOmittedPair}\left(U\right) \Leftrightarrow \left(\operatorname{card}\left(U\right) = m + 6 - 2 \land \exists x : \operatorname{Fin}\left(m + 6\right), (\exists y : \operatorname{Fin}\left(m + 6\right), (U^{c} = \left\{x, y\right\} \land \operatorname{edist}\left(C_{m + 6}, x, y\right) = 2))\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.IsOmittedPair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The distance is measured in the base cycle. The subset omits exactly those two vertices.

**Definition 1.4 (Alternating triple of a six-cycle).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (\operatorname{IsAlternatingTriple}\left(U\right) \Leftrightarrow \left(m + 6 = 6 \land \left(\operatorname{card}\left(U\right) = 3 \land \exists a : \operatorname{Fin}\left(m + 6\right), (U = \left\{a, a + 2, a + 4\right\})\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.IsAlternatingTriple` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The two possible sets are the two parity classes of the six-cycle.

**Theorem 1.5 (Uniform bound and equality cases).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (3 \le \operatorname{card}\left(U\right) \Rightarrow \left(\operatorname{card}\left(U\right) \le m + 6 - 2 \Rightarrow \left(\operatorname{edgeCount}\left(U\right) \le 2 \cdot \operatorname{card}\left(U\right) - 3 \land \left(\operatorname{edgeCount}\left(U\right) = 2 \cdot \operatorname{card}\left(U\right) - 3 \Leftrightarrow \left(\operatorname{IsInterval}\left(U\right) \lor \left(\operatorname{IsOmittedPair}\left(U\right) \lor \operatorname{IsAlternatingTriple}\left(U\right)\right)\right)\right)\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification` (`✓ std3`). ∎

*Resolves.* `Problems/vasilev-2026-cycle-square-interior-maximizers` (proved) by `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification` and `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.attains_bound`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilev-2026-cycle-square-interior-maximizers","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilev-2026-cycle-square-interior-maximizers","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.attains_bound","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The distance-two test uses MatchingCliqueCycle.cycle_distance, which gives the shorter cyclic separation as the graph distance. Connectedness identifies this distance with the finite extended distance. Every undirected edge of the square has exactly one forward start with step one or two. Writing N(w) for the number of cyclic occurrences of the binary word w, this gives the deficit 2k−e(U) = N(01)+N(001)+N(011). The size hypotheses force the deficit to be at least three. At deficit three, a single 01 gives one consecutive run, two 01s give the two omitted vertices two steps apart, and three 01s force strict alternation on six vertices. Each listed family has deficit three.

**Theorem 1.6 (Attainment for every admissible size).**

$$\forall m : \mathbb{N}, (\forall k : \mathbb{N}, (3 \le k \Rightarrow \left(k \le m + 6 - 2 \Rightarrow \exists U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (\operatorname{card}\left(U\right) = k \land \operatorname{edgeCount}\left(U\right) = 2 \cdot k - 3)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.attains_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The interval with vertices 0 through k−1 has cardinality k and attains the bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.IsAlternatingTriple`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.IsInterval`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.IsOmittedPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.attains_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.edgeCount`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/MatchingCliqueCycle](../Walks/MatchingCliqueCycle.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation](../ZeroForcing/GridPowerZeroForcingRefutation.md)
