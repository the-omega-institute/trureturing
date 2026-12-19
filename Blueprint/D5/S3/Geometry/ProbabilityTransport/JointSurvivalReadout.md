# Joint stability of survival and signed readout

## Abstract

One coupling controls survival and the integrated signed readout tail for the same capped profile.

**Theorem 1.1 (Transport of one profile with both bounds).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.joint_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.joint_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P and Q be finite measures on positive times and let pi couple them. The readouts F and G are integrable on their respective marginals. The paired signed transport theorem gives a single target profile k for a source profile h of zero signed mass. It preserves the absolute cap and gives separate upper bounds on the positive and negative part masses.

The two strict threshold indicators disagree on the half-open interval from min(F(w), G(v)) to max(F(w), G(v)). Its length is |F(w) − G(v)|. Integrating the absolute pointwise difference over thresholds bounds the change in the integrated absolute tail. The pointwise difference integral is bounded by the pi integral of the interval length weighted by the magnitude of the source profile. Both differences are therefore bounded by D, the cap times the pi integral of the interval length. The finite first moments and zero signed mass make each tail integrable. The same k controls every nonnegative survival threshold with bound C, the cap times the pi integral of |w − v|/max(w,v).

**Theorem 1.2 (Comparison with enlarged survival tolerance).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.shifted_both`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.shifted_both` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each measure, take the supremum of the integrated absolute signed tail over the capped zero-mass profiles with the stated part budgets and survival norm at most epsilon. Nonnegative budgets and tolerance admit the zero profile on both measures. Either supremum at epsilon is at most the other at epsilon + C plus D. The reverse inequality uses the coupling with its coordinates exchanged.

**Theorem 1.3 (Comparison at the same positive tolerance).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.same_tolerance`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.same_tolerance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For epsilon > 0, multiply the profile at enlarged tolerance by epsilon/(epsilon + C). Zero signed mass and the cap and budgets are preserved as feasibility conditions. Both norms scale with the profile. The two suprema at epsilon differ by at most epsilon/(epsilon + C) times D plus C/(epsilon + C) times M, where M is the cap times the greater first absolute readout moment. This argument uses the homogeneous survival constraint. An externally prescribed residual requires a separate estimate.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.joint_transport`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.same_tolerance`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout.shifted_both`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/GlobalSurvivalQuantization](GlobalSurvivalQuantization.md)
