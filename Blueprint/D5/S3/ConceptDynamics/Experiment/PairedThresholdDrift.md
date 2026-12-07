# Paired displacement at a detector threshold

## Abstract

The greatest increase of a strict detector threshold event under paired displacement.

**Theorem 1.1 (Sharp increase of a strict threshold event).**

Lean statement: `D5/S3/ConceptDynamics/Experiment/PairedThresholdDrift.greatest_threshold_drift`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Experiment/PairedThresholdDrift.greatest_threshold_drift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix reference readings, nonnegative trial weights, a strict upper threshold, and a flagged subset of the trials. The remaining paired readings may move by at most a given nonnegative radius. The greatest increase in event weight is the weight of reference readings at or below the threshold that are flagged or strictly above the threshold minus the radius.

A reading can add weight only when it moves from outside the event to inside. Unflagged readings attain the upper envelope by shifting upward by the radius. Choose flagged readings above the threshold. This preserves all reference events and realizes every allowed upward crossing.

The experiment uses separate matched pairs for both forced commands. Applying its calibration to the retained-bit comparison requires the paired marginals to agree with the natural conditional detector responses. Its finite-count exclusion uses synthetic data.

Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1739

## References

- Truth anchor: `D5/S3/ConceptDynamics/Experiment/PairedThresholdDrift.greatest_threshold_drift`
