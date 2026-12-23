# Period sets at every length

## Abstract

Uniform growth of the number of period sets over all Thue-Morse factors.

**Theorem 1.1 (A logarithmic lower bound).**

Lean statement: `D5/S1/Words/Complexity/ThueMorsePeriodSets.period_set_divergence`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Complexity/ThueMorsePeriodSets.period_set_divergence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At length n, collect the sets of positive periods below n over all starting positions. Doubling a factor and trimming at most one end preserves a copy of every comparison. Halving its even periods recovers the shorter period set. At even lengths from four onward, an unaligned factor has neither a one-letter nor a two-letter border, while aligned factors always have one of them. At lengths congruent to one modulo four from five onward, two trims have the same projection but differ on the two-letter border. Every two halvings therefore give a strict decrease until the length falls below four. Iteration gives at least k + 1 distinct period sets whenever n is at least four to the power k.

## References

- Truth anchor: `D5/S1/Words/Complexity/ThueMorsePeriodSets.period_set_divergence`
- Dependency: [D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd](ThueMorseReducedAbelianOdd.md)
