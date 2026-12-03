# Bounded Smyth completeness and nonexpansive iteration

## Abstract

The six conditions of Agyingi–Gaba Theorem 6.5 extend to possibly unbounded spaces.

**Theorem 1.1 (The unbounded analogue in Problem 8.3).**

$$\begin{aligned}\operatorname{SeqConvergence}\left(Q\right) \iff \operatorname{BoundedSmyth}\left(Q\right)\\\operatorname{SeqConvergence}\left(Q\right) \iff \operatorname{DirectedConvergence}\left(Q\right)\\\operatorname{SeqConvergence}\left(Q\right) \iff \operatorname{PreservesDirected}\left(Q\right)\\\operatorname{SeqConvergence}\left(Q\right) \iff \operatorname{PreservesSeq}\left(Q\right)\\\operatorname{SeqConvergence}\left(Q\right) \iff \operatorname{BoundedYonedaContinuous}\left(Q\right)\\\operatorname{SeqConvergence}\left(Q\right) \iff \operatorname{YonedaContinuous}\left(Q\right)\\\begin{aligned}\operatorname{SeqConvergence}\left(Q\right) \longrightarrow \forall T, a, \operatorname{Nonexpansive}\left(T\right) \longrightarrow a \leq \operatorname{T}\left(a\right) \longrightarrow\\\operatorname{Bounded}\left(O\right) \longrightarrow \exists s, \operatorname{IsLUB}\left(O, s\right) \land \operatorname{SymmConverges}\left(x, s\right) \land \operatorname{IsLeast}\left(F, s\right)\end{aligned}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuasiMetric/AgyingiGaba83.problem8_3` (`✓ std3`). ∎

*Resolves.* `Problems/agyingi-gaba-2026-problem-8-3` (proved) by `D5/S3/Topology/QuasiMetric/AgyingiGaba83.problem8_3`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"agyingi-gaba-2026-problem-8-3","declaration_gid":"D5/S3/Topology/QuasiMetric/AgyingiGaba83.problem8_3","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v2#S8.Thmtheorem3>.

*Commentary.*

Problem 8.3 of arXiv:2611.32417v2 asks for the unbounded analogue of the numbered six-condition Theorem 6.5. The q-hyperconvex T₀ space Q has a finite nonnegative real-valued directed distance with the triangle inequality and a partial order given by the zero relation. The double-ball intersection property quantifies over sets of center and radii triples, which represent indexed families by taking their range. Boundedness means a common upper bound for both orders of the distance.

SeqConvergence requires every bounded increasing sequence to converge symmetrically to its ambient supremum. BoundedSmyth requires symmetric convergence of every bounded left K-Cauchy net over a nonempty directed preorder. DirectedConvergence requires every nonempty bounded directed subset to converge as its own net to its ambient supremum. PreservesDirected and PreservesSeq require every nonexpansive self-map to preserve each existing ambient supremum of a nonempty directed subset and of an increasing natural sequence, respectively.

For a nonempty directed subset with supremum s, choose a member a. The cofinal tail above a lies between a and s and has diameter at most the directed distance from s to a. This tail has supremum s, and its nonexpansive image is cofinal in the full image by monotonicity. An increasing sequence with supremum s is bounded between its first term and s.

YonedaContinuous requires every nonexpansive self-map to preserve Yoneda limits of left K-Cauchy nets over nonempty directed preorders. BoundedYonedaContinuous imposes a boundedness hypothesis on those nets. The equivalent unrestricted clause applies because any left K-Cauchy net with a Yoneda limit has a bounded tail. The bounded-supremum and copower formulas are proved from the double-ball property, following Theorem 3.1 and Proposition 3.3.

In the orbit conclusion, T is a nonexpansive self-map, x is the sequence of iterates of T at a, O is its range, and F is the set of fixed points of T above a. The limit s is the ambient supremum of O and least in F. The hypothesis that a is postfixed supplies monotonicity of the orbit.

## References

- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba83.problem8_3`
