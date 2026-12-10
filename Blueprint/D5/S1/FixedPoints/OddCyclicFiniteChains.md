# Odd-Sign Cyclic Finite Chains

## Abstract

Periodic states, exact periods and transient bounds for odd-sign cyclic finite chains.

**Definition 1.1 (One reversing edge).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.SingleSeam`

*Formalization.* `D5/S1/FixedPoints/OddCyclicFiniteChains.SingleSeam` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The seam is indexed by its outgoing edge. Every other edge preserves the weak order.

**Definition 1.2 (Prescribed edge signs).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.SignedEdges`

*Formalization.* `D5/S1/FixedPoints/OddCyclicFiniteChains.SignedEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The prescribed weak signs constrain inputs in the valid rank intervals.

**Theorem 1.3 (Odd sign reorientation).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.odd_sign_reorientation`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/OddCyclicFiniteChains.odd_sign_reorientation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Toggle the prescribed sign at the chosen seam to obtain an even pattern. The even orientation then yields the site reflections. Capping each input before applying the reflections extends the resulting single-seam edge maps to all natural ranks. The reflection is involutive on valid states and intertwines the two synchronous updates in both directions.

**Definition 1.4 (Local periodic ranks).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicRanks`

*Formalization.* `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicRanks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The alphabet at a site is the set of valid ranks fixed by the square of its full-cycle return map.

**Theorem 1.5 (Periodic states and squared returns).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodic_iff_two_rounds`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/OddCyclicFiniteChains.periodic_iff_two_rounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full return crosses the reversing seam once and is antitone. Its square is monotone, so its periodic ranks on a total order are fixed. A valid global state is periodic exactly when two full rounds fix the entire state, equivalently when each site carries one of its local periodic ranks.

**Definition 1.6 (Increasing periodic labels).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicAlphabet`

*Formalization.* `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicAlphabet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Travel transports the local periodic sets bijectively. Increasing enumeration gives the same alphabet size at each site.

**Definition 1.7 (Rotation with seam reversal).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.wordTick`

*Formalization.* `D5/S1/FixedPoints/OddCyclicFiniteChains.wordTick` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A tick moves all letters one place forward. The letter crossing the seam is reversed in the ordered alphabet.

**Definition 1.8 (Words of periodic ranks).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicWord`

*Formalization.* `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The product of the local periodic sets is the type of valid periodic states. Enumerating each factor in increasing order gives one word of length k.

**Theorem 1.9 (Periodic word dynamics).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodic_word_tick`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/OddCyclicFiniteChains.periodic_word_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonseam edge induces an increasing bijection on the common alphabet and hence acts as the identity on its labels. The seam induces the unique order-reversing bijection. The common alphabet size is positive for nonempty chains and fits inside every site.

**Theorem 1.10 (Exact global least periods).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.period_spectrum`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/OddCyclicFiniteChains.period_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One revolution reverses every letter and two revolutions restore the word. A period dividing k forces every letter to be the unique midpoint, which exists for odd r. For each positive divisor d of 2k that does not divide k, the periodic extension with d/2 copies of a letter followed by d/2 copies of its reversal realizes exact period d when r is at least two. The periods describe the full synchronous state. For k = 1 the nonconstant period is two, and for k = 2 it is four. In the bijective Boolean case r = 2, the period support agrees with Theorem 4 of Demongeot, Melliti, Noual, Regnault and Sené (arXiv:2204.10686v1). The even-sign companion has ordinary rotation and permits each positive divisor of k when two equilibrium labels exist.

**Theorem 1.11 (Equilibrium count).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.equilibrium_count`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/OddCyclicFiniteChains.equilibrium_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The constant midpoint word is the unique equilibrium when r is odd. An even alphabet has no midpoint or equilibrium.

**Theorem 1.12 (Upper bound for the first periodic tick).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChains.synchronous_acceptance`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/OddCyclicFiniteChains.synchronous_acceptance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each travelling coordinate reaches a size-m site within L ticks. Up to its first periodic rank, successive visits to that site are distinct and consume at most m minus r nonperiodic ranks. Local periodic membership propagates along each edge, so the global state is periodic by k(m minus r) plus L. A size-one chain forces r = 1, and when r = 1 the periodic restriction consists of the unique equilibrium.

## References

- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.SignedEdges`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.SingleSeam`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.equilibrium_count`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.odd_sign_reorientation`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.period_spectrum`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicAlphabet`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicRanks`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodicWord`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodic_iff_two_rounds`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.periodic_word_tick`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.synchronous_acceptance`
- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChains.wordTick`
- Dependency: [D5/S1/FixedPoints/CyclicFiniteChains](CyclicFiniteChains.md)
