# Finite meet filters and identifiable channel pushforwards

## Abstract

Actual finite controlled meet observations

**Theorem 1.1 (Actual iid upper-filter power).**

Lean statement: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_meet_filter_power`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_meet_filter_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Represent each finite semilattice atom by its principal ideal. The existing full iid coupon intersection mass gives the exact power of each upper-filter probability for arbitrary channel maps and real weights.

**Theorem 1.2 (Common-anchor observation equals rooted-channel observation).**

Lean statement: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_rooted_observation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_rooted_observation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Idempotent meet with an initial principal ideal turns every further draw into the rooted channel. The equality is for the actual complete coupon intersection law at positive horizon.

**Theorem 1.3 (Full observation identifies precisely the channel pushforward).**

Lean statement: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_observation_eq_iff_push`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_observation_eq_iff_push` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Regroup actual iid atom sums by principal ideal and use the existing positive-horizon intersection identifiability theorem. Two nonnegative hidden laws have equal full observations precisely when their channel pushforwards agree.

**Theorem 1.4 (Common-anchor observation identifies rooted pushforwards).**

Lean statement: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_anchored_observation_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_anchored_observation_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each anchor and each positive number of draws, exact full common-anchor observation equality is equivalent to equality of the actual rooted meet pushforward laws.

**Theorem 1.5 (Controlled observation equality is stacked channel equality).**

Lean statement: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_controlled_observation_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_controlled_observation_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equality test holds simultaneously for arbitrary channels with dependent finite semilattice output types, without requiring injective channel maps. The native equality mechanism is the input to separately written rank, adaptive testing and sample-complexity arguments, which are not claimed kernel-native here.

**Theorem 1.6 (Controlled common-anchor observations equal stacked rooted probability laws).**

Lean statement: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_controlled_anchored_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_controlled_anchored_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common hidden anchor induces a possibly different actual meet anchor in each channel. Equality of all such positive-horizon preanchored observations is exactly the collection of separate channel rooted pushforward equality constraints.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_anchored_observation_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_controlled_anchored_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_controlled_observation_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_meet_filter_power`
- Truth anchor: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_observation_eq_iff_push`
- Truth anchor: `D5/S3/Combinatorics/Probability/ControlledMeetObservation.actual_rooted_observation`
- Dependency: [D5/S3/Combinatorics/Probability/CouponIntersectionInverse](CouponIntersectionInverse.md)
