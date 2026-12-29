# Bounded-cut primitivity and exact mixed-orbit subset sums

## Abstract

CyclicBoundedCut

This formalizes the bounded-cut primitivity and exact two-state subset-sum sublemmas of the written all-loss circular-word extension (#1594), separately from the prior equality classification #486 and Request #4373. The cyclic table endpoint uses ZMod as in PeriodicReport. This module does not establish the full inverse-design classification or its time complexity.

**Theorem 1.1 (Agreement on a full period forces the shift).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.prefix_agreement_forces_period`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.prefix_agreement_forces_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The periodic extension reduces every index to its representative below p; agreement on that prefix then translates back to every index.

**Theorem 1.2 (Complementary translation is a period).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.complementary_period`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.complementary_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive shift p is inverted by the q minus p shift in a q-periodic extension.

**Theorem 1.3 (Bounded-cut primitivity).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.bounded_cut_primitive`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.bounded_cut_primitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nontrivial period or its complement has length at most q minus L when twice L is at most q. The long agreement interval then forces the witness shift to be a period, contradicting actual disagreement.

**Theorem 1.4 (Bounded-cut primitivity for a cyclic output table).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.zmod_bounded_cut_primitive`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.zmod_bounded_cut_primitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the statement on a residue-indexed output table, using the same ZMod interface as PeriodicReport and its actual nontrivial-shift primitivity predicate.

**Theorem 1.5 (Exact local subset sums).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.orbitTotals_iff_pick`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.orbitTotals_iff_pick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each path is either skipped or selected once; local recursive sum states correspond precisely to those literal choices, including repeated sizes.

**Theorem 1.6 (Empty local selection).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.zero_mem_orbitTotals`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.zero_mem_orbitTotals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Skipping every path always yields zero.

**Theorem 1.7 (Full local selection).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.sum_mem_orbitTotals`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.sum_mem_orbitTotals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Selecting every path yields the total orbit size.

**Theorem 1.8 (Local sum bound).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.orbitTotals_le_sum`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.orbitTotals_le_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every reachable subset sum is at most the total of all path sizes.

**Theorem 1.9 (Exact literal mixed-flag reachability).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.orbitReach_iff_literalReach`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.orbitReach_iff_literalReach` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recursively specified local totals correspond exactly to actual choices at every orbit; the flag is true when an orbit has a strictly interior selected count.

**Theorem 1.10 (Initial unmixed state).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.unmixed_nil`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.unmixed_nil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Before processing orbits, the only unmixed total is zero.

**Theorem 1.11 (Initial mixed state).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.mixed_nil`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.mixed_nil` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No mixed orbit is present before any orbit is processed.

**Theorem 1.12 (Unmixed sumset recurrence).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.unmixed_cons`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.unmixed_cons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

To remain unmixed a new orbit contributes exactly an endpoint, either zero or its full size.

**Theorem 1.13 (Mixed sumset recurrence).**

Lean statement: `D5/S0/Automata/CyclicBoundedCut.mixed_cons`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/CyclicBoundedCut.mixed_cons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Either an earlier mixed orbit persists with any reachable new local sum, or an unmixed prior state becomes mixed through a strict interior sum.

## References

- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.bounded_cut_primitive`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.complementary_period`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.mixed_cons`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.mixed_nil`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.orbitReach_iff_literalReach`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.orbitTotals_iff_pick`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.orbitTotals_le_sum`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.prefix_agreement_forces_period`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.sum_mem_orbitTotals`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.unmixed_cons`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.unmixed_nil`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.zero_mem_orbitTotals`
- Truth anchor: `D5/S0/Automata/CyclicBoundedCut.zmod_bounded_cut_primitive`
