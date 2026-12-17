# Rounded paths on a comparability chain

## Abstract

Rounded cut paths certify chain coverage, and monotone endpoint scans compute their allowed transition windows.

A cut of a chain indexed from 0 to c is a state x from 0 to 2c. Its lower endpoint is floor(x/2) and its upper endpoint is floor((x+1)/2). With an interval count μ and common height h, the edge from (a,b) to (d,e) requires b≤d and μ(b,d)≤h≤μ(a,e).

**Theorem 1.1 (Coverage by endpoints and strict inner intervals).**

Lean statement: `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.recoverLongChain_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.recoverLongChain_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the ranking contains every vertex of an increasing chain, a successful direct recovery returns an admissible height, an accepted path, and its exact assembled list. Each chain index is either a cut endpoint or in a successive strict inner interval. The padded list starts with the entire filtered inner list, so membership in that list gives coverage directly.

**Theorem 1.2 (Fixed padding for an accepted transition).**

Lean statement: `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.transition_has_fixed_padded`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.transition_has_fixed_padded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a duplicate-free ranking and an increasing chain in a transitive Boolean relation, an accepted transition at h below the ranking length selects exactly the fixed list for its four endpoints and height. The list has no duplicates and has length h. It contains every ranked vertex in the inner interval and lies in the outer interval.

**Theorem 1.3 (Forward scan computes the transition windows).**

Lean statement: `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.contains_iff_transition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.contains_iff_transition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When μ is nondecreasing under interval inclusion, the computed half-open window for each cut contains exactly the destinations that satisfy the transition inequalities. The left endpoint is the first successful lower test and the exclusive right endpoint is the first upper failure after the ordering condition. Both endpoints are monotone in the source cut.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.contains_iff_transition`
- Truth anchor: `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.recoverLongChain_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.transition_has_fixed_padded`
