# Actual literal positive cap allocation and exposed face arithmetic

## Abstract

CFMPPositiveEscapeLocus

**Definition 1.1 (Literal physical corner slot table).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.vertexSlots`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.vertexSlots` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Three physical edge slots incident to each of the four literal vertex labels.

**Definition 1.2 (Literal five incident owner table).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.incidentTable`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.incidentTable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Five owner labels incident to each actual vertex in the 18-cell carrier.

**Theorem 1.3 (Exact actual vertex owner incidence).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.literal_vertex_owner_table`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.literal_vertex_owner_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a physical vertex the existential literal actual slot label coincides exactly with one of the stated five owner labels.

**Definition 1.4 (Uniform ideal rational allocation).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.goldenIdealSlot`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.goldenIdealSlot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact normalized ideal local angles three fifths on low pair and one fifth on the four high slots.

**Theorem 1.5 (Exact ideal corner sum).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_ideal_vertex_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_ideal_vertex_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every physical local corner in the literal ideal allocation has normalized angle sum one.

**Theorem 1.6 (Exact actual uniform owner target).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_ideal_actual_owner_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_ideal_actual_owner_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing over all literal physical occurrences of a quotient owner gives normalized 18/5.

**Theorem 1.7 (Uniform cap degree identity).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_slot_times_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_slot_times_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each literal actual slot its normalized angle times its actual owner degree equals 18/5.

**Definition 1.8 (Scaled rational cap allocation).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaledAngle`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaledAngle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicit local slot angle scales by its actual owner's target relative to the uniform cap.

**Theorem 1.9 (Positive scaled local angle).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaled_angle_strict_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaled_angle_strict_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive target gives strictly positive scaled local slot values.

**Theorem 1.10 (Strict scaled local corner below cap).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaled_angle_strict_corner`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaled_angle_strict_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When all owner targets are strictly below the normalized cap 18/5, the scaled local corner sum is strictly below one. Global convex co-volume and unboundedness remain written theory.

**Definition 1.11 (Exact literal affine exposed target map).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.faceTarget`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.faceTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Explicit normalized target formula derived in the written theory.

**Theorem 1.12 (Exact exposed face linear compatibility).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_linear_compatibility`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_linear_compatibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit target formula obeys the five linear compatibility equations when the simplex parameters sum to one.

**Theorem 1.13 (Exact effective parameter recovery).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_parameter_recovery`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_parameter_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The six exposed face parameters recover linearly from the indicated owner targets.

**Theorem 1.14 (Sharp exposed-face maximum lower bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_minimax_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_minimax_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the segment parameters are nonnegative and simplex parameters sum to one, at least one of owners three and four has normalized target at least six. This is the specific exposed face, not the global cap threshold.

**Theorem 1.15 (Exact full-turn squared-distance decomposition).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact sum-of-squares and linear decomposition; it is nonnegative beyond 149/3 when the segment parameters are nonnegative.

**Theorem 1.16 (Exposed face squared-distance lower bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_min`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_min` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With nonnegative segment parameters and simplex sum one, squared full-turn target distance is at least 149/3.

**Theorem 1.17 (Exact minimizer certificate).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The given explicit face parameter vector attains the squared distance 149/3. Actual ordinary realization and analytic inverse Jacobian remain established in written theory.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.faceTarget`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_linear_compatibility`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_minimax_lower`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_parameter_recovery`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_attained`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_decomposition`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.face_target_squared_distance_min`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.goldenIdealSlot`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_ideal_actual_owner_sum`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_ideal_vertex_budget`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.golden_slot_times_degree`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.incidentTable`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.literal_vertex_owner_table`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaledAngle`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaled_angle_strict_corner`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.scaled_angle_strict_positive`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus.vertexSlots`
- Dependency: [D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralBoundaryCarrier](../ProjectiveVolume/CFMPLiteralBoundaryCarrier.md)
