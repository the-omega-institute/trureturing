# Aliabadi’s full critical-set asymptotics

## Abstract

Logarithmic asymptotics for Aliabadi’s full critical set.

**Definition 1.1 (Counting window).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.window`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.window` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Filter the natural interval from one through the natural floor of a real cutoff by membership in the specified set.

**Definition 1.2 (Four residue multipliers).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.residueMultiplier`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.residueMultiplier` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

In residue order 0, 1, 2, 3 the integer multipliers are (m+1)(1−m²), 1−m², m²+1, and (m+1)².

**Definition 1.3 (Winning seed sums).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.wins`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.wins` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Multiply the nonnegative residue of the multiplier times the seed sum modulo m(m²+1) by m. A seed sum wins when this is at least the seed sum times (m+1)².

**Definition 1.4 (winsDecidable).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.winsDecidable`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.winsDecidable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.5 (Weight of one residue class).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.winnerWeight`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.winnerWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Sum c−1 over winning sums c in the interval from two through m²+1. The summand counts the ordered positive pairs with sum c.

**Definition 1.6 (Distinguished residue weight).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedWeight`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

There are three retained residues at m=3 and four at m at least four.

**Definition 1.7 (Full leading coefficient).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalCoefficient`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Sum the winning weights over the four residues and divide by 8 log m.

**Definition 1.8 (Distinguished leading coefficient).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedCoefficient`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Divide the distinguished residue weight by 8 log m.

**Definition 1.9 (Non-distinguished leading coefficient).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.otherCoefficient`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.otherCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Subtract the distinguished leading coefficient from the full leading coefficient.

**Definition 1.10 (Distinguished values).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedValues`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedValues` (`✓ std3`).

*Citation.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

The distinguished set consists of the values from the seed pair (1,1) at indices t+1 for t at least two.

**Definition 1.11 (Natural Q-walk values).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.qNatural`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.qNatural` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

The natural value is the integer Q-walk representation from the two given seeds, taken at index t+1.

**Definition 1.12 (Critical set with ties).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalSet`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalSet` (`✓ std3`).

*Citation.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

A natural number belongs when both walks have a maximum index and the Q maximum is at least the P maximum.

**Theorem 1.13 (Question 6.2 with bounded error).**

$$\forall m \in \mathbb{N},\; 3 \leq m \longrightarrow (\exists C \in \mathbb{R},\; C = \operatorname{criticalCoefficient}\left(m\right) \land 0<C \land fun x \mapsto \lvert\operatorname{window}\left(\operatorname{criticalSet}\left(m\right), x\right)\rvert - C \cdot \log x = \operatorname{littleOAtTop}\left((fun x \mapsto \log x)\right)) \land fun x \mapsto \lvert\operatorname{window}\left(\operatorname{criticalSet}\left(m\right), x\right)\rvert - \operatorname{criticalCoefficient}\left(m\right) \cdot \log x = \operatorname{bigOAtTop}\left((fun x \mapsto 1)\right) \land fun x \mapsto \lvert\operatorname{window}\left(\operatorname{intersection}\left(\operatorname{criticalSet}\left(m\right), \operatorname{distinguishedValues}\left(\operatorname{qNatural}\left(m\right)\right)\right), x\right)\rvert - \operatorname{distinguishedCoefficient}\left(m\right) \cdot \log x = \operatorname{bigOAtTop}\left((fun x \mapsto 1)\right) \land fun x \mapsto \lvert\operatorname{window}\left(\operatorname{criticalSet}\left(m\right) \setminus \operatorname{distinguishedValues}\left(\operatorname{qNatural}\left(m\right)\right), x\right)\rvert - \operatorname{otherCoefficient}\left(m\right) \cdot \log x = \operatorname{bigOAtTop}\left((fun x \mapsto 1)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalSet_counts` (`✓ std3`). ∎

*Resolves.* `Problems/aliabadi-2026-slow-recurrence-question-6-2` (proved) by `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalSet_counts`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aliabadi-2026-slow-recurrence-question-6-2","declaration_gid":"D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalSet_counts","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

For fixed m ≥ 3, does there exist a constant Cₘ > 0 such that |I_{Tₘ}(Qₘ) ∩ [1,x]| = Cₘ log x + o(log x)? If so, determine Cₘ and describe the contribution from non-distinguished initial pairs. This is Question 6.2 on printed page 12. The coefficient is determined explicitly. For each fixed m, the full, distinguished and complementary counts all have bounded error as the real cutoff goes to positive infinity. The natural-number window counts distinct values and the critical set includes ties. The distinguished contribution is measured by intersecting the critical set with the (1,1) sequence.

## References

- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalCoefficient`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalSet`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalSet_counts`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedCoefficient`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedValues`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.distinguishedWeight`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.otherCoefficient`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.qNatural`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.residueMultiplier`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.window`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.winnerWeight`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.wins`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/CriticalSet.winsDecidable`
- Dependency: [D5/S1/Recurrence/SlowRecurrence/SeedClasses](SeedClasses.md)
