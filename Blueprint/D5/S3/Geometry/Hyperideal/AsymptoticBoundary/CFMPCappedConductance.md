# Exact capped conductance scalar optimization

## Abstract

CFMPCappedConductance

**Definition 1.1 (Positive aggregate split cost).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.splitCost`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.splitCost` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar cost sums squared normalized route masses divided by the selected conductance and the total conductance of the other routes.

**Definition 1.2 (Half-cap excess).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.capExcess`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.capExcess` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The maximum of zero and the two excess conductances over half the available total, in doubled coordinates.

**Definition 1.3 (Capped conductance expression).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.capConductance`

*Formalization.* `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.capConductance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar expression equals the total conductance minus the squared cap excess divided by that total.

**Theorem 1.4 (Sharp unconstrained split bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_unconstrained_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_unconstrained_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive selected and remaining conductances imply a universal lower bound on the two-group split cost, using the protected parallel voltage theorem.

**Theorem 1.5 (Unconstrained split attainment).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_unconstrained_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_unconstrained_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proportional split attains the lower bound for two positive conductances.

**Theorem 1.6 (Sharp active half-cap bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_half_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_half_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the selected positive conductance dominates the positive remaining total, every split at or below one half costs at least the half split.

**Theorem 1.7 (Reciprocal half-split cost).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.half_reciprocal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.half_reciprocal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two positive conductances the reciprocal cost at the half split is exactly four times their product divided by their sum.

**Theorem 1.8 (Active conductance identity).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.half_conductance_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.half_conductance_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cap-excess expression for two conductance groups equals the explicit product quotient whenever the total is positive.

**Theorem 1.9 (Inactive caps).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_inactive`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_inactive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If neither doubled apex conductance exceeds the total, the cap expression is the uncapped total.

**Theorem 1.10 (Active left cap).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_left_active`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_left_active` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the left conductance dominates the remaining total, which bounds the right conductance, the cap expression is the explicit product quotient.

**Theorem 1.11 (Symmetric cap expression).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_symmetric`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_symmetric` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exchanging the two capped apex choices preserves the scalar conductance.

**Theorem 1.12 (Exact scalar conic hypograph).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_hypograph`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_hypograph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under nonnegative conductances and a total at least their sum, the capped conductance inequality is equivalent to the displayed scalar rotated-product lift, including zero total. This is not a native proof of matrix feasibility or geometric realization.

**Theorem 1.13 (Other apex half-cap feasibility).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.other_half_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.other_half_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the other apex conductance is between zero and the positive remaining total, proportional allocation of the remaining half obeys its cap.

**Theorem 1.14 (Lone enabled apex expression).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_lone_apex`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_lone_apex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single positive apex with no remaining conductance gives zero in the capped conductance expression.

**Theorem 1.15 (Zero-total conductance).**

Lean statement: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_all_disabled`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_all_disabled` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The all-disabled scalar expression is zero. The full finite-carrier policy and geometry theorem remain separately written.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.capConductance`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.capExcess`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_all_disabled`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_hypograph`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_inactive`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_left_active`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_lone_apex`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.cap_symmetric`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.half_conductance_identity`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.half_reciprocal`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.other_half_feasible`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.splitCost`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_half_lower`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_unconstrained_attained`
- Truth anchor: `D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance.split_unconstrained_lower`
- Dependency: [D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPConductanceCollision](CFMPConductanceCollision.md)
