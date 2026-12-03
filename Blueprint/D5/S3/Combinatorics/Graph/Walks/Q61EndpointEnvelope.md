# Two-endpoint envelopes for marked returns

## Abstract

Two-endpoint reconstruction and strict cutoffs for three-score min-plus walks.

Each original literal closing mark leaves Bob's three scores in the form (min(v+y,v), v+y, v), where y is the difference of columns 1 and 2 and lies in [−2,2].

**Theorem 1.1 (Two actual endpoint vectors determine all three scores).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.endpointScores_eq_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.endpointScores_eq_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix v and a closed interval [L,U] for y. Each output column of a min-plus word has the form min(y+a,b) because the row-zero input min(v+y,v) contributes to both branches. If ℓⱼ and rⱼ are the actual scores at L and U, the score in column j is exactly min(y−L+ℓⱼ,rⱼ). This includes the empty word and singleton intervals. Appending an edge updates each endpoint vector by the original three-score min-plus map.

**Theorem 1.2 (A common legal suffix preserves dominance).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.pareto_prune`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.pareto_prune` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare two prefixes of equal length with the same start and current Alice phase. If the retained prefix is at least as large in all six endpoint scores, the reconstruction gives coordinatewise dominance at every marked-boundary input. Min-plus monotonicity preserves that order along any common legal suffix. The replacement preserves total length and cannot lower a terminal score or the gain in mean score.

**Theorem 1.3 (A breakpoint attains the maximum gain).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.replayMaximum_physical`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.replayMaximum_physical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In replay units, scale scores by three and remove the common input offset. The input is (min(Y,0),Y,0) for Y = 3y in [−6,6]. The output sum minus (Y + min(Y,0)) is nine times the physical mean gain. It is affine between −6, 0, 6 and the three column kinks rⱼ−ℓⱼ−6, with endpoint readouts taken in replay units. The kinks lie in the interval because each output is nondecreasing with slope at most one. One of these candidates therefore attains the maximum over every physical input.

**Theorem 1.4 (A strict prefix cutoff holds through the closing mark).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.strict_cutoff_of_replay_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.strict_cutoff_of_replay_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonpositive diagonal sum on every unrewarded edge makes the mean nonincreasing along the suffix. If the prefix's maximum replay gain is strictly below a target, every completion through the closing mark stays strictly below it before reward. For the increment–halt instance, the shortest eligible final length m gives the cutoff −9ℓₘ, where ℓₘ is the target mean loss. The targets in gain units are nondecreasing with length, so the cutoff also applies to longer eligible completions. Equality is retained.

Section 18 of theory PR 63 uses these bounds for the exact value at every reward in the original increment–halt primitive graph pair. The standalone enumeration table for lengths 9 through 18 uses exact arithmetic replay and is outside this Lean module. https://github.com/the-omega-institute/trureturing-source-theories/pull/63

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.endpointScores_eq_envelope`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.pareto_prune`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.replayMaximum_physical`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope.strict_cutoff_of_replay_bound`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState](Q61ExactMarkedTwoState.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes](Q61OriginalReturnAxes.md)
