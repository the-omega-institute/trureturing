# Fisher information of finite adaptive transcripts

## Abstract

Finite adaptive transcripts have an exact Fisher chain rule and a two-point deficit controlled by prefix overlap.

A single policy selects a setting from the observed prefix at each round. The outcome type can depend on the setting. The empty prefix has mass one, and appending an outcome multiplies the current mass by its conditional mass curve. Near each parameter under consideration these curves are nonnegative and sum to one, and they are differentiable at the parameter. Fisher information sums squared mass derivatives divided by the mass, with a zero contribution at a zero mass.

**Lemma 1.1 (Appending an outcome).**

Lean statement: `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.prefixMass_extend`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.prefixMass_extend` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every parameter, prefix and outcome of the selected setting, the mass of the extended transcript is the product of the prefix mass and the conditional outcome mass.

**Theorem 1.2 (Consistent prefix marginals).**

Lean statement: `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.prefixMass_marginal`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.prefixMass_marginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any round and any fixed prefix, summing the extended masses over the selected setting's outcomes recovers the prefix mass as an equality of curves in a neighborhood of the parameter.

**Theorem 1.3 (Fisher chain rule).**

Lean statement: `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.fisher_chain_rule`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.fisher_chain_rule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Fisher information of the full transcript through n rounds is the sum, from round zero through round n−1, of the selected one-round information averaged under the law of the prefix before that round. On positive masses the product rule adds the two scores. Differentiating conditional normalization centers the increments, so the cross term vanishes. At an outcome of zero mass the mass derivative vanishes by local nonnegativity.

**Theorem 1.4 (Two-point Fisher deficit).**

Lean statement: `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.averageTranscriptFisher_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.averageTranscriptFisher_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose every setting has Fisher information at most Q at each of two parameter values, and its average at those values is at most C. For every n the mean of the two transcript informations is bounded above by nQ minus Q−C times the sum of the prefix overlaps through prefix length n−1. Each overlap sums the smaller of the two masses of the same prefix. At a given prefix the setting agrees at both parameters, so the two nonnegative deficits can both be weighted by that smaller mass. Opposite parameter values give the two-sign instance.

## References

- Truth anchor: `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.averageTranscriptFisher_le`
- Truth anchor: `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.fisher_chain_rule`
- Truth anchor: `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.prefixMass_extend`
- Truth anchor: `D5/S3/Analytic/Probability/AdaptiveTranscriptFisher.prefixMass_marginal`
