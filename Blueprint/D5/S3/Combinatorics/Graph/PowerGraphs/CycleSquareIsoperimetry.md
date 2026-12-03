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

**Definition 1.5 (Cyclic predicate count).**

$$\forall m : \mathbb{N}, (\forall P : \operatorname{Fin}\left(m + 6\right) \to Prop, (\operatorname{count}\left(P\right) = \operatorname{card}\left(\operatorname{filter}\left(\operatorname{univ}\left(\operatorname{Fin}\left(m + 6\right)\right), P\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.count` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The predicate on vertices is decidable.

**Lemma 1.6 (Translation preserves the count).**

$$\forall m : \mathbb{N}, (\forall P : \operatorname{Fin}\left(m + 6\right) \to Prop, (\forall d : \operatorname{Fin}\left(m + 6\right), (\operatorname{count}\left(\Lambda x \mapsto \operatorname{P}\left(x + d\right)\right) = \operatorname{count}\left(P\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.count_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The predicate is decidable. Translation is a bijection with inverse subtraction.

**Definition 1.7 (Count forward edge starts).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (\forall d : \operatorname{Fin}\left(m + 6\right), (\operatorname{stepEdges}\left(U, d\right) = \operatorname{count}\left(\Lambda x \mapsto x \in U \land x + d \in U\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.stepEdges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

A start counts when both endpoints belong to the set.

**Definition 1.8 (Embed forward starts as undirected pairs).**

$$\forall m : \mathbb{N}, (\forall d : \operatorname{Fin}\left(m + 6\right), (\left(\neg d + d = 0\right) \Rightarrow \forall x : \operatorname{Fin}\left(m + 6\right), (\operatorname{apply}\left(\operatorname{edgeEmbedding}\left(d\right), x\right) = \operatorname{Sym2}\left(x, x + d\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.edgeEmbedding` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The twice-step hypothesis excludes a collision from reversing the endpoints.

**Definition 1.9 (Count run starts).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (\operatorname{b}\left(U\right) = \operatorname{count}\left(\Lambda x \mapsto \left(\neg x \in U\right) \land x + 1 \in U\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.b` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Each 01 transition starts a run of members.

The counts p₀, p₁ and isolated₁ count the patterns 001, 011 and 010. The identities edge₁_count and edge₂_count add b and p₀+p₁ respectively to the one-step and two-step counts to recover the size of the set. The identity b_eq_p₁_add_isolated splits the 01 transitions by their next bit. For a proper set, p₁_zero_iff characterizes the absence of 011 by the absence of adjacent members.

**Lemma 1.10 (Propagate a predicate around the cycle).**

$$\forall m : \mathbb{N}, (\forall P : \operatorname{Fin}\left(m + 6\right) \to Prop, (\forall x : \operatorname{Fin}\left(m + 6\right), (\operatorname{P}\left(x\right) \Rightarrow \operatorname{P}\left(x + 1\right)) \Rightarrow \forall a : \operatorname{Fin}\left(m + 6\right), (\operatorname{P}\left(a\right) \Rightarrow \forall x : \operatorname{Fin}\left(m + 6\right), (\operatorname{P}\left(x\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.forward_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

For any initial vertex a and target x, repeatedly adding one reaches x.

**Lemma 1.11 (A nonempty proper set starts a run).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (\operatorname{Nonempty}\left(U\right) \Rightarrow \left(\operatorname{Nonempty}\left(U^{c}\right) \Rightarrow 0 < \operatorname{b}\left(U\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.b_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

Without a 01 transition, nonmembership propagates around the cycle.

**Lemma 1.12 (Characterize intervals by one run start).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (0 < \operatorname{card}\left(U\right) \Rightarrow \left(\operatorname{card}\left(U\right) < m + 6 \Rightarrow \left(\operatorname{IsInterval}\left(U\right) \Leftrightarrow \operatorname{b}\left(U\right) = 1\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.interval_iff_b_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

A nonempty proper set with one run start consists of a single cyclic interval.

**Theorem 1.13 (Uniform bound and equality cases).**

$$\forall m : \mathbb{N}, (\forall U : \operatorname{Finset}\left(\operatorname{Fin}\left(m + 6\right)\right), (3 \le \operatorname{card}\left(U\right) \Rightarrow \left(\operatorname{card}\left(U\right) \le m + 6 - 2 \Rightarrow \left(\operatorname{edgeCount}\left(U\right) \le 2 \cdot \operatorname{card}\left(U\right) - 3 \land \left(\operatorname{edgeCount}\left(U\right) = 2 \cdot \operatorname{card}\left(U\right) - 3 \Leftrightarrow \left(\operatorname{IsInterval}\left(U\right) \lor \left(\operatorname{IsOmittedPair}\left(U\right) \lor \operatorname{IsAlternatingTriple}\left(U\right)\right)\right)\right)\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification` (`✓ std3`). ∎

*Resolves.* `Problems/vasilev-2026-cycle-square-interior-maximizers` (proved) by `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification` and `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.attains_bound`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilev-2026-cycle-square-interior-maximizers","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilev-2026-cycle-square-interior-maximizers","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.attains_bound","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kristiyan Vasilev (2026). *The Edge-Isoperimetric Inequality for Powers of Cycles*. DOI: [10.55630/mem.2026.55.078-084](https://doi.org/10.55630/mem.2026.55.078-084). URL: <https://arxiv.org/abs/2601.06912v1>.

*Commentary.*

The distance-two test uses MatchingCliqueCycle.cycle_distance, which gives the shorter cyclic separation as the graph distance. Connectedness identifies this distance with the finite extended distance. Every undirected edge of the square has exactly one forward start with step one or two. Writing N(w) for the number of cyclic occurrences of the binary word w, this gives the deficit 2k−e(U) = N(01)+N(001)+N(011). The size hypotheses force the deficit to be at least three. At deficit three, a single 01 gives one consecutive run, two 01s give the two omitted vertices two steps apart, and three 01s force strict alternation on six vertices. Each listed family has deficit three.

**Theorem 1.14 (Attainment for every admissible size).**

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
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.b`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.b_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.count`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.count_add`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.edgeCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.edgeEmbedding`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.forward_closed`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.interval_iff_b_eq_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.stepEdges`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/MatchingCliqueCycle](../Walks/MatchingCliqueCycle.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation](../ZeroForcing/GridPowerZeroForcingRefutation.md)
