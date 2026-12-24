# Vasilyev’s Question 7.3

## Abstract

One positive-integer set has infinitely many cycles and an orbit tending to infinity.

**Theorem 1.1 (One map with infinitely many cycles and a divergent orbit).**

$$\exists S \in \operatorname{Set}\left(\mathbb{N}\right),\; S \subseteq P \land \left(\operatorname{Tendsto}\left(\lambda (k: \mathbb{N}) \mapsto \operatorname{iterate}\left(\operatorname{T}\left(S\right), k, 1\right), atTop, atTop\right) \land \operatorname{Infinite}\left(\operatorname{image}\left(\operatorname{periodicOrbit}\left(\operatorname{T}\left(S\right)\right), \operatorname{intersection}\left(P, \operatorname{periodicPts}\left(\operatorname{T}\left(S\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence.vasilyev_question73` (`✓ std3`). ∎

*Resolves.* `Problems/vasilyev-2026-cycles-and-divergence-question-7-3` (proved) by `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence.vasilyev_question73`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vasilyev-2026-cycles-and-divergence-question-7-3","declaration_gid":"D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence.vasilyev_question73","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

Question 7.3 in §7 of arXiv:2611.20344v2 asks, “Is there a map with infinitely many cycles and a divergent orbit (Theorem 4.4)?” The map is the positive-integer map of Definition 1.1, which uses the ceilings of 3x/2 and x/2 according to membership in the same set S. The symbol P denotes the set of positive natural numbers.

For each natural threshold choose a sufficiently large upper convergent s/r to log(3/2)/log 2. The positive deficit δ = 1 − (3/2)ʳ/2ˢ is at most 10⁻⁶. The starting interval [(27/25)/δ, (109/100)/δ] is above the threshold, and every integer there indivisible by 16 closes after r up steps and s down steps.

A start can meet the all-up orbit during the up run only if it already belongs to that orbit, which excludes at most one start. For the down run, each remaining length can account for at most one start. For a hit at all-up index i and remaining down length k < s, the phase (i − i₀) − kθ lies in one translated logarithmic window, where i₀ is the first all-up index above the lower starting endpoint minus 1 and θ = log(2)/log(3/2). The endpoint k = s is counted separately. The finite bounds and the rational margin leave an eligible start outside both exclusions.

Shorten each avoiding return to a cycle with disjoint up and down sources. Choose successively higher cycles and put their up sources together with the all-up orbit of 1 into S. The resulting map realizes all those cycles, and its orbit from 1 tends to positive infinity.

## References

- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence.vasilyev_question73`
- Dependency: [D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic](VasilyevCyclesAndDivergence/Arithmetic.md)
- Dependency: [D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance](VasilyevCyclesAndDivergence/Avoidance.md)
- Dependency: [D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles](VasilyevCyclesAndDivergence/Cycles.md)
