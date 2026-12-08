# Admissible Cycle Parts of Tadpole Sets

## Abstract

The cycle parts of detour different-distance sets on tadpoles with a positive-length tail.

**Definition 1.1 (AdmissibleCyclePart).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.AdmissibleCyclePart`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.AdmissibleCyclePart` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

AdmissibleCyclePart(C) holds for a singleton, a pair whose two values have opposite parity when m is even, or the residue class with label values congruent to a modulo q, where q > 1 is an odd divisor of m, Nat.div(m,q) ≥ 3 and 1 ≤ a < q.

**Theorem 1.2 (nonempty).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

AdmissibleCyclePart.nonempty gives C.Nonempty for every AdmissibleCyclePart(C).

**Theorem 1.3 (ne_univ).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.ne_univ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.ne_univ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

AdmissibleCyclePart.ne_univ shows C ≠ Finset.univ for m ≥ 3 and AdmissibleCyclePart(C).

**Theorem 1.4 (midpointClosed).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.midpointClosed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.midpointClosed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

AdmissibleCyclePart.midpointClosed gives CycleMidpointClosed(C) when m ≥ 3 and AdmissibleCyclePart(C).

**Theorem 1.5 (injOn_cycleDepth).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.injOn_cycleDepth`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.injOn_cycleDepth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

AdmissibleCyclePart.injOn_cycleDepth gives Set.InjOn cycleDepth on C coerced to a set when m ≥ 3 and AdmissibleCyclePart(C).

**Definition 1.6 (attachedPath).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Given hm proving m ≥ 3, attachedPath(hm,n) is the disjoint sum of the singleton zero label in Fin m and Finset.univ in Fin n.

**Theorem 1.7 (attachedPath_isDDD).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_isDDD`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_isDDD` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If hm proves m ≥ 3, then IsDDD(attachedPath(hm,n)) for every n.

**Theorem 1.8 (attachedPath_card).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If hm proves m ≥ 3, then card(attachedPath(hm,n)) = n + 1.

**Theorem 1.9 (subset_attachedPath_of_toLeft_empty).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.subset_attachedPath_of_toLeft_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.subset_attachedPath_of_toLeft_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

If hm proves m ≥ 3 and a finset S in Vertex(m,n) has empty toLeft(S), then S ⊆ attachedPath(hm,n).

**Theorem 1.10 (attachedPath_maximal).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_maximal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_maximal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Given hm proving m ≥ 3 and n ≥ 1, attachedPath(hm,n) satisfies Maximal IsDDD.

**Theorem 1.11 (Admissibility of the nonempty cycle part).**

$$\forall (m, n : \mathbb{N}), \forall (S : \operatorname{Finset}\left(\operatorname{Vertex}\left(m, n\right)\right)), (3 \leq m \land 1 \leq n \land \operatorname{IsDDD}\left(S\right) \land \operatorname{Finset.Nonempty}\left(\operatorname{Finset.toLeft}\left(S\right)\right)) \implies \operatorname{AdmissibleCyclePart}\left(\operatorname{Finset.toLeft}\left(S\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.admissibleCyclePart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

Let C be the nonempty cycle part toLeft(S) of a detour different-distance set. IsDDD.admissibleCyclePart gives AdmissibleCyclePart(C). Its admissible shapes are a singleton, an opposite-parity pair on an even cycle, or the full class of labels congruent to a modulo an odd divisor q of m, with q > 1, m/q ≥ 3, and 1 ≤ a < q. Midpoint closure gives the three branches. The tail and mixed observer conditions impose the two extra restrictions on the residue-class branch.

Modulus one would select the full cycle. The distinct labels 1 and m − 1 have the same detour distance from the attachment, so every tail observer ties them and must be selected. The resulting full vertex set violates properness.

If q > 1 and a = 0, the selected labels q and m − q likewise have equal attachment depth. In particular this forces the tail vertex of height 1 into S. The cycle observer at x = (q + 1)/2 ties label q with that tail vertex. Indeed the shorter arc from 0 to x has length x and the shorter arc from x to q has length x − 1, giving detour distances m − x + 1 to both selected vertices. Since 0 < x < q, this observer lies outside the zero class, contradicting closure under mixed ties.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.AdmissibleCyclePart`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.admissibleCyclePart`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_isDDD`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.attachedPath_maximal`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.injOn_cycleDepth`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.midpointClosed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.ne_univ`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.nonempty`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover.subset_attachedPath_of_toLeft_empty`
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/CycleClassification](CycleClassification.md)
