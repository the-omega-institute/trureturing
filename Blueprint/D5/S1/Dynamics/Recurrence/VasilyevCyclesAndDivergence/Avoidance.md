# Avoiding the all-up orbit

## Abstract

Logarithmic windows and charge uniqueness bound the number of starts that hit the all-up orbit.

**Theorem 1.1 (One logarithmic window for all remaining down lengths).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.moving_logarithmic_window`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.moving_logarithmic_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

Suppose 0 < H, L ≤ H and H < (3/2)(L − 1). Choose the first index i₀ for which Y, the i₀-th up iterate of 1, exceeds L − 1. Put l = log((L − 1)/(Y + 1))/log(3/2) and h = log(H/Y)/log(3/2).

If the i-th up iterate of 1 reaches a point in [L,H] after k down steps, then i ≥ i₀ and (i − i₀) − k log(2)/log(3/2) lies in [l,h]. Use the exact down-iterate interval and the upper and lower up-iterate bounds from Y, then take logarithms. The same bounds give l ≤ h and (h − l) log(3/2) ≤ (H − L + 2)/(L − 1).

**Theorem 1.2 (One possible start per remaining down length).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.down_charge_unique`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.down_charge_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

For fixed k, an all-up vertex that reaches a positive start in [L,H] after k down steps lies between 2ᵏ(L − 1) and 2ᵏH. The inequality H < (3/2)(L − 1) makes this interval too narrow to contain two distinct all-up vertices. The down iterate of the unique possible vertex determines the start.

**Theorem 1.3 (A start survives both exclusions).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.eligible_survives`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.eligible_survives` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

There are at least (15/16)(H − L) − 2 eligible integers. At most one is excluded by the up run, and the down exclusions inject into the set of translated-window hit indices with s inserted separately. Counting the union proves that a start survives when s(h − l) + s(sθ − r) + 5 < (15/16)(H − L).

## References

- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.down_charge_unique`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.eligible_survives`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance.moving_logarithmic_window`
- Dependency: [D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic](Arithmetic.md)
