# Common reports with bounded noise and grouped errors

## Abstract

When can two finite labelled signals explain exactly the same corrupted observation?

Each setting reports two real coordinates in a known order. For two candidate words, let δᵢ be their maximum absolute coordinate difference at setting i. A report has a common set of at most e known erasures. Each candidate can additionally disregard up to f arbitrary groups of its own choice. All other reported coordinates must lie within ε of that candidate. A value registered at an erased coordinate has no effect. Write C for existence of one such report and erasure set, and B for the count of groups with δᵢ>2ε.

**Theorem 1.1 (The exact shared-report criterion).**

$$epsilon \ge 0 \implies (C \Leftrightarrow B \le e+2f)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/NoisyLabelledGroupConfusion.common_iff_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If both candidates are normal at an unerased setting, their two predicted coordinates can differ by at most 2ε, by the triangle inequality through the common observation. Therefore every group counted by B belongs to the union of the erasure set and the two candidate-specific corruption sets. Counting that union yields the bound.

Conversely, erase up to e of the over-threshold groups. Split the rest into two sets, each having size at most f. On groups corrupted only for the first candidate, report the second prediction; on groups corrupted only for the second, report the first prediction. At every remaining unerased group take the coordinatewise midpoint of the two predictions. There each candidate is within ε of the common report. The midpoint also works when δᵢ=2ε, explaining the strict inequality in the count.

At ε=0 the criterion counts unequal labelled blocks. If different legal inputs of a particular sensor disagree in at least N−1 settings, common reports are impossible whenever 2f+e<N−1. With positive noise, the criterion gives the corresponding order-statistic test on the list of real block distances. It covers the empty menu and budgets exceeding the number of settings. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7357800841

## References

- Truth anchor: `D5/S3/Observer/Conditioning/NoisyLabelledGroupConfusion.common_iff_count`
