# Native Tadpole Observer Conditions

## Abstract

A test for detour different-distance sets using cycle labels and tail heights.

**Definition 1.1 (Vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Vertex(m,n) is Fin m ⊕ Fin n.

**Definition 1.2 (tadpole).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tadpole`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tadpole` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

On Vertex(m,n), tadpole uses cycleGraph m on the left, pathGraph n on the right, and one edge joining labels of value zero across the two parts.

**Definition 1.3 (pathLengths).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.pathLengths`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.pathLengths` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

pathLengths(x,y) is the set of natural numbers k for which there is a native walk p from x to y with p.IsPath and p.length = k.

**Definition 1.4 (detourDistance).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.detourDistance`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.detourDistance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

detourDistance(x,y) is sSup(pathLengths(x,y)) in the natural numbers.

**Definition 1.5 (cycleDistance).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a,b in Fin m, cycleDistance(a,b) = max(val(a − b),val(b − a)), where the two subtractions are in Fin m.

**Theorem 1.6 (cycleDistance_eq_of_ne).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance_eq_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance_eq_of_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For distinct a,b in Fin m, let the gap be (a.val − b.val) + (b.val − a.val) using natural subtraction. Then cycleDistance(a,b) = m − min(gap,m − gap).

**Definition 1.7 (IsDDD).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.IsDDD`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.IsDDD` (`✓ std3`).

*Citation.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

IsDDD(S) requires S.Nonempty, S ≠ Finset.univ, and unequal detourDistance values from every vertex outside S to each pair of distinct vertices in S.

**Definition 1.8 (maximalOrders).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.maximalOrders`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.maximalOrders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

maximalOrders(m,n) consists of the natural numbers r for which some finset S in Vertex(m,n) satisfies Maximal IsDDD S and S.card = r.

**Definition 1.9 (cycleDepth).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDepth`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDepth` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For u in Fin m, cycleDepth(u) = cycleDistance(0,u), with the zero label in Fin m.

**Definition 1.10 (tailHeight).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tailHeight`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tailHeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For i in Fin n, tailHeight(i) = i.val + 1.

**Theorem 1.11 (cycleDistance_eq_iff_add_eq).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance_eq_iff_add_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance_eq_iff_add_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For NeZero m and x,u,v in Fin m with u ≠ v, cycleDistance(x,u) = cycleDistance(x,v) if and only if x + x = u + v in Fin m.

**Definition 1.12 (TailMidpointClosed).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.TailMidpointClosed`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.TailMidpointClosed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For every i,j in T and k in Fin n, TailMidpointClosed(T) requires k in T when 2 · tailHeight(k) = tailHeight(i) + tailHeight(j).

**Definition 1.13 (ObserverConditions).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.ObserverConditions`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.ObserverConditions` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

ObserverConditions(C,T) has five fields. For distinct u,v in C, cycle_pair_cycle requires each x in Fin m with x + x = u + v to belong to C. If cycleDepth(u) = cycleDepth(v), cycle_pair_tail requires all labels in Fin n to belong to T. The tail_midpoint field is TailMidpointClosed(T). For u in C and i in T, mixed_pair_cycle requires each x in Fin m tying them to belong to C, meaning cycleDistance(x,u) = cycleDepth(x) + tailHeight(i). The mixed_pair_tail field requires each j in Fin n with tailHeight(i) = cycleDepth(u) + 2 · tailHeight(j) to belong to T.

**Theorem 1.14 (isDDD_disjSum_iff).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.isDDD_disjSum_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.isDDD_disjSum_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For m ≥ 3, C a finset in Fin m and T a finset in Fin n, IsDDD(disjSum(C,T)) is equivalent to nonemptiness and properness of disjSum(C,T) together with ObserverConditions(C,T).

**Theorem 1.15 (tail_heights_progression).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tail_heights_progression`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tail_heights_progression` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For a TailMidpointClosed finset T in Fin n of cardinality at least two, there are natural numbers a and s with s % 2 = 1 such that a height h belongs to the image of T under tailHeight exactly when h = a + r · s for some r < T.card.

**Theorem 1.16 (Detour different-distance sets and closure under ties).**

$$\forall (m, n : \mathbb{N}), \forall (S : \operatorname{Finset}\left(\operatorname{Vertex}\left(m, n\right)\right)), 3 \leq m \implies (\operatorname{IsDDD}\left(S\right) \iff (\operatorname{Finset.Nonempty}\left(S\right) \land S \neq \operatorname{Finset}.\operatorname{univ} \land \operatorname{ObserverConditions}\left(\operatorname{Finset.toLeft}\left(S\right), \operatorname{Finset.toRight}\left(S\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.isDDD_iff_observerConditions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

The tadpole has a cycle of length m and a path of n edges attached at cycle label 0. The selected cycle and tail labels form toLeft(S) and toRight(S), respectively. A tail label i has positive height tailHeight(i) = i.val + 1. Finset.univ is the full vertex set. A detour different-distance set is nonempty and proper, and each vertex outside it distinguishes each pair of distinct selected vertices by their longest simple-path lengths. Equivalently, every observer that ties such a pair must belong to S.

The function cycleDistance(x,u) gives the longer arc length for distinct labels and zero on the diagonal. A cycle vertex x and a tail vertex at height i have distance cycleDepth(x) + i. Two tail vertices have distance equal to the absolute difference of their heights.

For a pair of distinct selected cycle labels u and v, select every cycle observer x with 2x ≡ u + v modulo m. If cycleDepth(u) = cycleDepth(v), select every tail observer. For a pair of selected tail vertices, select the tail observer at their midpoint whenever its height is an integer. Every cycle observer distinguishes distinct tail heights.

For a selected cycle label u and a selected tail height i, select each cycle observer x satisfying cycleDistance(x,u) = cycleDepth(x) + i and each tail observer of height j satisfying i = cycleDepth(u) + 2j. Together these five closure conditions cover every tie of a distinct selected pair and give both directions of the test.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.IsDDD`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.ObserverConditions`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.TailMidpointClosed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDepth`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance_eq_iff_add_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.cycleDistance_eq_of_ne`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.detourDistance`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.isDDD_disjSum_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.isDDD_iff_observerConditions`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.maximalOrders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.pathLengths`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tadpole`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tailHeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeClosure.tail_heights_progression`
- Dependency: [D5/S3/Combinatorics/Graph/Barbell/DetourDistance](../Barbell/DetourDistance.md)
- Dependency: [D5/S3/Combinatorics/Graph/Lollipop/DetourDistance](../Lollipop/DetourDistance.md)
- Dependency: [D5/S3/Combinatorics/Graph/Sunlet/DetourPath](../Sunlet/DetourPath.md)
