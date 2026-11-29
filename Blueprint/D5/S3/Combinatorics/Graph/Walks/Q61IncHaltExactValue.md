# Exact physical value of the increment–halt game

## Abstract

Unconditional literal increment-halt value with legal offline Bob endpoints.

Alice chooses a legal walk and Bob minimizes the total reward over his legal offline walks. The proof uses a bounded entry path, repetitions of a winning period, and tight padding to arbitrary horizon. The concrete replay discharges the upper bound. https://arxiv.org/html/2603.21449v1#S6.Thmlemma1 https://github.com/the-omega- institute/trureturing-source-theories/pull/63

**Theorem 1.1 (Bob's offline minimum is attained).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.offline_bob_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.offline_bob_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each legal Alice walk, the min-plus payoff equals the minimum attained by a legal Bob walk with free endpoints.

**Theorem 1.2 (Adjacent winning periods tie at the thresholds).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.breakpoint_periods`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.breakpoint_periods` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The periods of nineteen and nine edges tie at the first threshold. The periods of nine and two edges tie at the second.

**Theorem 1.3 (Every finite horizon has an attained maximum).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real reward and nonempty set of allowed Alice starts, the maximum exists at each horizon. Dividing by the horizon gives the piecewise limit identified in the upper module.

**Theorem 1.4 (Exact value with free endpoints).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_free_value`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_free_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both of Alice's endpoints are free, and scores use the original three Bob states and physical reward units.

**Theorem 1.5 (Exact value from every prescribed Alice start).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_fixed_start_value`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_fixed_start_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same value limit holds from every phase with Alice's final phase free.

**Theorem 1.6 (The first marked zero-loss return has length nineteen).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.shortest_return`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.shortest_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nineteen-edge return ends with all scores zero from zero scores. Every return from P with one final mark and nonnegative ending mean takes at least nineteen edges.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.breakpoint_periods`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_fixed_start_value`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_free_value`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.offline_bob_minimum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.shortest_return`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Concrete](Q61IncHaltReplay/Concrete.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper](Q61IncHaltValue/Upper.md)
