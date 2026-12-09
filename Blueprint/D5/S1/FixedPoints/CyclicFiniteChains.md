# Synchronous Cyclic Finite Chains

## Abstract

The periodic restriction and sharp transient of synchronous cyclic finite chains.

**Definition 1.1 (Valid rank states).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.Valid`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.Valid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each site i the natural rank lies in the initial segment of length n(i). Every nonempty finite chain admits this rank representation.

**Definition 1.2 (Synchronous tick).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.tick`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.tick` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each site reads the predecessor at the preceding tick and applies the map on the incoming edge.

**Definition 1.3 (Travelling rank).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.travel`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.travel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A single rank travels forward along successive edges. Its site after t ticks is i plus t modulo k.

**Definition 1.4 (Full-round map).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.round`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.round` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rank returns to its original site after k ticks. A full round is a monotone self-map when all edges preserve order.

**Theorem 1.5 (Period divides one revolution).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.periodic_iff_round_fixed`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChains.periodic_iff_round_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A periodic state is periodic under its k-tick update. Each coordinate then follows a periodic orbit of a monotone return map on a total order. Comparing its first two ranks makes the sequence monotone, so the original rank is fixed. The converse follows from k being positive.

**Definition 1.6 (Forward distance).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.distance`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.distance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The least nonnegative forward displacement from i to j is the representative of j minus i modulo k.

**Definition 1.7 (Equilibrium states).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.Equilibria`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.Equilibria` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A valid state is an equilibrium exactly when a simultaneous tick fixes every coordinate.

**Definition 1.8 (Fixed ranks).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.RoundFixed`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.RoundFixed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The valid fixed ranks of a full round at a site form the alphabet at that site.

**Definition 1.9 (Equilibria and return-map fixed ranks).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.equilibriumCoordinate`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.equilibriumCoordinate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluation at any site is bijective. Transport a fixed rank forward around the entire cycle to recover the unique equilibrium.

**Definition 1.10 (Canonical words of equilibria).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.periodicWord`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.periodicWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each coordinate of a valid periodic state determines one equilibrium. Conversely, taking the corresponding coordinate of each label constructs a periodic state.

**Theorem 1.11 (Rotation of equilibrium labels).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.periodicWord_tick`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChains.periodicWord_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The incoming edge carries each coordinate of its equilibrium to the next coordinate of the same equilibrium. The canonical word therefore shifts by one position per synchronous tick.

**Definition 1.12 (Finite fixed-rank set).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.fixedRanks`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.fixedRanks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite range of valid ranks is filtered by the fixed-point equality.

**Theorem 1.13 (Feasible equilibrium counts).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.equilibrium_card_bounds`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChains.equilibrium_card_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bounded monotone orbit from zero reaches a fixed rank. Each site's fixed set lies in its finite chain, so the equilibrium count is between one and its size.

**Theorem 1.14 (Synchronous acceptance bound).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.synchronous_acceptance`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChains.synchronous_acceptance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let m be a smallest site size and r the equilibrium count. If every starting site reaches a size-m site within L forward ticks, all travelling ranks are fixed by their return maps after k times (m minus r) plus L ticks. Fixed-rank equality propagates along all later edges.

**Theorem 1.15 (Exact periods).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.period_spectrum`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChains.period_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive divisor of k occurs when two labels are available. Mark positions divisible by the proposed period with one label and use a different label elsewhere. The word returns after that period and no smaller positive shift.

**Theorem 1.16 (Unique-equilibrium settling).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.unique_equilibrium_settles`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChains.unique_equilibrium_settles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the equilibrium alphabet has a single element, every periodic word is constant, so the acceptance time also bounds settling to that equilibrium.

**Theorem 1.17 (Sharp synchronous transient).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.synchronous_sharpness`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChains.synchronous_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the minimum size m and maximize the first arrival time at a size-m site over all starting sites. The resulting L is less than k. For every equilibrium count r between one and m, use a maximizing start. At site i reserve the bottom n(i) minus r plus one ranks for a capped active transfer. Reserve the remaining r minus one ranks for permanent relative labels. Increment only on the edge entering the start. The active return map at a smallest site fixes only its highest active rank. Starting with zero, at each time s strictly below k times (m minus r plus one) plus L, the travelling rank is the integer quotient of s by k. For t strictly below T = k times (m minus r) plus L, this formula gives different ranks at t and t plus k. The state at T is periodic by the acceptance theorem.

**Definition 1.18 (Coordinate order reflection).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.reflect`

*Formalization.* `D5/S1/FixedPoints/CyclicFiniteChains.reflect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A selected coordinate of rank a in a chain of size n is reflected to n minus one minus a.

**Theorem 1.19 (Even-sign reduction).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChains.even_sign_reorientation`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChains.even_sign_reorientation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reflect ranks on the sites selected by the prefix parity. Even total parity closes the orientation across the last edge. The same involution transports systems in both directions between a prescribed even sign pattern and the order-preserving model. It preserves validity and intertwines each synchronous tick, so periods, equilibrium counts and first periodic ticks transfer. In Quantum Geometry, section 34.3, the two cosine responses reverse order on the invariant real interval [0, 1]. The finite-chain theorem uses the same sign pattern on finite ranks. Contraction gives the real cosine model its separate convergence statement. For two chains, the maximal first-hit distance is zero for equal sizes and one for unequal sizes, giving the sharp times twice (m minus r) and twice (m minus r) plus one, respectively. A tick swaps the two equilibrium labels. Equal labels give a fixed state and distinct labels give period two. Demongeot, Melliti, Noual, Regnault and Sené, Theorem 4 in arXiv:2204.10686, report the known recurrence and period counts for Boolean automata cycles. For an even sign pattern with identity or negation on sites of size two, every state is periodic and there are two equilibria. This gives the zero-transient instance m = r = 2 and L = 0. The finite-chain construction allows noninjective responses and determines the exact transient for arbitrary positive chain sizes and feasible equilibrium counts.

## References

- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.Equilibria`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.RoundFixed`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.Valid`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.distance`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.equilibriumCoordinate`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.equilibrium_card_bounds`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.even_sign_reorientation`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.fixedRanks`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.period_spectrum`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.periodicWord`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.periodicWord_tick`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.periodic_iff_round_fixed`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.reflect`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.round`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.synchronous_acceptance`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.synchronous_sharpness`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.tick`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.travel`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChains.unique_equilibrium_settles`
