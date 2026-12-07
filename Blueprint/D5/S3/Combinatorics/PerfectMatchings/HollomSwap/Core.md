# Perfect matchings and strict two-edge swaps

## Abstract

Perfect matchings and strict two-edge swaps

In a complete graph the vertices in two distinct matching edges are distinct. Both alternate pairings are represented by the two orders of the endpoints of the second edge. The target n stays fixed when scoring a swap.

**Definition 1.1 (Perfect).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Perfect`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Perfect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite set of unordered edges is perfect if every edge has distinct endpoints and every vertex belongs to exactly one of its edges.

**Definition 1.2 (Edges).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.edges`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.edges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number of edges of the specified colour in the given finite edge set.

**Definition 1.3 (Dev).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.dev`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.dev` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer number of edges of a given colour in the finite set, minus the target n.

**Definition 1.4 (Score).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum over the entire finite palette of absolute integer deviations from n. This is the unscaled score in Hollom equation (1.2) and journal equation (2).

**Definition 1.5 (Swap).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.swap`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.swap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Erase the unordered edges ab and xy, then insert ax and by.

**Definition 1.6 (Strict).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Strict`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Strict` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every ordered choice a, b, x, y representing two distinct matched edges ab and xy, the swap inserting ax and by strictly increases the score. Choosing y, x for the last two entries tests the other pairing.

**Theorem 1.7 (Unique edge).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.unique_edge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.unique_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two edges of a perfect matching incident to the same vertex coincide.

**Theorem 1.8 (Score eq twice).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_eq_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_eq_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the edge set has n times the number of colours many edges, the score equals twice the sum over colours of the positive parts of the deviations.

**Theorem 1.9 (Perfect card).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.perfect_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.perfect_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On any finite vertex type, twice the size of a perfect matching is the number of vertices.

**Theorem 1.10 (Swap perfect).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.swap_perfect`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.swap_perfect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two distinct edges of a perfect matching, the swap produces a perfect matching on the same vertices.

**Theorem 1.11 (Dev swap).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.dev_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.dev_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same hypotheses, the new deviation at any colour equals the old deviation minus the two indicators of that colour on the erased edges plus the two indicators on the inserted edges.

**Theorem 1.12 (Sum dev).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.sum_dev`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.sum_dev` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the edge set has n times the number of colours many edges, the deviations over all colours sum to zero.

**Theorem 1.13 (Score two profile).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_two_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_two_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the matching-size equality, score two gives distinct colours s and d, and the deviation at every colour i is the indicator of i equal to s minus the indicator of i equal to d.

**Theorem 1.14 (Cross no deficit of surplus).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.cross_no_deficit_of_surplus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.cross_no_deficit_of_surplus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite host with a strict perfect matching of score two, the matching-size equality and the displayed surplus and deficit profile, take distinct matched edges ab and xy with ab of surplus colour. The colour of ax differs from the deficit colour.

**Theorem 1.15 (Cross not both deficit of deficit).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.cross_not_both_deficit_of_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.cross_not_both_deficit_of_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite host with a strict perfect matching of score two, the matching-size equality and the displayed surplus and deficit profile, take distinct matched edges ab and xy with ab of deficit colour. At least one of ax and by has colour different from the deficit colour.

**Definition 1.16 (Host).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.host`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.host` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite set of all unordered pairs of distinct vertices of the complete graph.

**Definition 1.17 (Balanced).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Balanced`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Balanced` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every palette element the number of host edges of that colour equals n times the number of vertices minus one, with the subtraction performed before multiplication.

**Theorem 1.18 (Score nonneg).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The score of every finite edge set at every target is nonnegative.

**Theorem 1.19 (Unrestricted upper).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.unrestricted_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.unrestricted_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive n and a finite host with twice n times the palette size many vertices, every strict perfect matching has score at most zero if the palette size is at most two and at most two otherwise. There is no host balance hypothesis.

**Theorem 1.20 (Gap upper).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.gap_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.gap_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same strict perfect matching M and for any finite edge set N, the score of M minus the score of N under the same colouring and target is at most two.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Balanced`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Perfect`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.Strict`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.cross_no_deficit_of_surplus`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.cross_not_both_deficit_of_deficit`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.dev`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.dev_swap`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.edges`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.gap_upper`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.host`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.perfect_card`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_eq_twice`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_nonneg`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.score_two_profile`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.sum_dev`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.swap`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.swap_perfect`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.unique_edge`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.unrestricted_upper`
