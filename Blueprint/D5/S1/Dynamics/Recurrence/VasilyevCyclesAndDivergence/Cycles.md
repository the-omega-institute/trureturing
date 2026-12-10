# Realizing infinitely many cycles

## Abstract

Arbitrarily high avoiding returns give distinct cycles for one common up-down map.

**Definition 1.1 (Infinitely many cycles and divergence from 1).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles.Question73`

*Formalization.* `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles.Question73` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

Vasilyev’s Question 7.3 allows the divergent orbit to start anywhere among the positive integers. The repository’s formulation fixes the start to 1 and requires convergence to positive infinity. One set S of positive integers chooses the up step at its members and the down step elsewhere. The formulation counts periodic orbits of positive points modulo cyclic rotation. https://arxiv.org/html/2611.20344v2#S7.Thmtheorem3

**Theorem 1.2 (A common set from arbitrarily high avoiding returns).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles.question73_of_avoiding_returns`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles.question73_of_avoiding_returns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

Assume that every natural threshold admits a return starting above that threshold at a vertex at least 2. It has a positive up run followed by a positive down run, and both runs avoid the all-up orbit of 1.

Follow the up run to its first positive index that also occurs on the down run before the return. Keep the down suffix from that intersection. The least-index choice makes the up and down source sets disjoint, and the shortened cycle retains the original start and stays above the threshold.

Vasilyev’s Remark 4.4 constructs coexistence with finitely many cycles. Here arbitrarily high avoiding returns let us choose each successive cycle above the greatest vertex of its predecessor. Put the all-up orbit of 1 and all selected up-source sets into S. Cycle separation and avoidance keep every down source outside S. The selected periodic orbits are pairwise distinct modulo cyclic rotation, and the iterates from 1 are the up iterates, which tend to positive infinity. https://arxiv.org/html/2611.20344v2#S4.Thmtheorem4

## References

- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles.Question73`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles.question73_of_avoiding_returns`
- Dependency: [D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic](Arithmetic.md)
