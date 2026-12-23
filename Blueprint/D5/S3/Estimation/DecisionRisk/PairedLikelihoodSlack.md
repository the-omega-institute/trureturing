# Paired trajectories and likelihood-test slack

## Abstract

Opposite decision errors on paired trajectories force slack in a finite likelihood bound.

**Theorem 1.1 (A shared target mass bounds the sum of pair prices).**

Lean statement: `D5/S3/Estimation/DecisionRisk/PairedLikelihoodSlack.likelihood_dual_slack_ge_pair_price`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/PairedLikelihoodSlack.likelihood_dual_slack_ge_pair_price` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each endpoint, give a target mass, a real score, and a decision error in [0,1]. Each paired atom has nonnegative mass. Count both endpoints of every atom toward the same target mass budget. For positive-mass pairs, the two endpoint errors sum to one and the pair price is at most the negative part of each endpoint score.

The sum of target mass times score times error is bounded above by the sum of target mass times positive score, minus the total mass-weighted pair price. The proof first prices each positive-mass pair, then sums both endpoint projections with multiplicity.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/PairedLikelihoodSlack.likelihood_dual_slack_ge_pair_price`
