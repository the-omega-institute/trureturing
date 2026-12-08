# Midpoint Closure on Tadpole Cycle Labels

## Abstract

The shapes of nonempty finite sets closed under cyclic midpoints.

**Definition 1.1 (CycleMidpointClosed).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.CycleMidpointClosed`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.CycleMidpointClosed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

For C a finset in Fin m, CycleMidpointClosed(C) requires every x in Fin m with x + x = u + v in Fin m to belong to C whenever u,v are distinct members of C.

**Definition 1.2 (CycleMidpointShape).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.CycleMidpointShape`

*Formalization.* `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.CycleMidpointShape` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

CycleMidpointShape(C) holds when C is a singleton, C is a pair with distinct val parities and m is even, or there are natural numbers a,q such that q is odd, q divides m, Nat.div(m,q) ≥ 3 and a < q, and each x in Fin m belongs to C exactly when x.val % q = a.

**Theorem 1.3 (cycleMidpointShape).**

Lean statement: `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.cycleMidpointShape`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.cycleMidpointShape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

IsDDD.cycleMidpointShape applies to any m ≥ 3 and native IsDDD finset S with nonempty toLeft(S). Its conclusion is CycleMidpointShape(toLeft(S)).

**Theorem 1.4 (Classification of midpoint-closed cycle sets).**

$$\forall (m : \mathbb{N}), \forall (C : \operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right)), (0 < m \land \operatorname{Finset.Nonempty}\left(C\right)) \implies (\operatorname{CycleMidpointClosed}\left(C\right) \iff \operatorname{CycleMidpointShape}\left(C\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.cycleMidpointClosed_iff_cycleMidpointShape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ammar Alsinai and Hanan Ahmed (2026). *Detour different-distance sets in graphs*. DOI: [10.48550/arXiv.2611.26653](https://doi.org/10.48550/arXiv.2611.26653). URL: <https://arxiv.org/abs/2611.26653v1>.

*Commentary.*

CycleMidpointClosed requires C to contain every label x satisfying 2x ≡ u + v modulo m for distinct u and v in C. CycleMidpointShape allows a singleton, an opposite-parity pair when m is even, or an entire residue class a modulo an odd divisor q of m, with 0 ≤ a < q and m/q ≥ 3. The residue-class case includes modulus one and classes through label 0.

With at least two selections, ordinary midpoint closure on the ordered labels makes them an arithmetic progression with odd step. An even gap between the last label and the first label lifted by m would force a selected midpoint within that gap, so the wrap gap is odd as well. For a pair, the two odd gaps make m even and the labels have opposite parity. For at least three labels, the midpoint of the last label and the lifted second label must be the lifted first label. This makes the wrap gap equal to the common step, so the progression fills a residue class.

A singleton has no distinct pair, and an opposite-parity pair has no midpoint modulo an even m. For a residue class, reduce the midpoint congruence modulo q. Since q is odd, cancellation of 2 puts the midpoint in the same class.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.CycleMidpointClosed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.CycleMidpointShape`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.cycleMidpointClosed_iff_cycleMidpointShape`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tadpole/CycleClassification.cycleMidpointShape`
- Dependency: [D5/S3/Combinatorics/Graph/Lollipop/DetourDistance](../Lollipop/DetourDistance.md)
- Dependency: [D5/S3/Combinatorics/Graph/Tadpole/NativeClosure](NativeClosure.md)
