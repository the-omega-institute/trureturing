# Physical upper bounds for the increment–halt game

## Abstract

Finite-horizon upper bound for the increment-halt value and the first zero-loss return.

The first mark contributes at most one reward to the upper estimate. Later marked pieces use the short-return loss certificate or the length bound. Unmarked tails cannot increase the unrewarded mean.

**Theorem 1.1 (Three affine rates give the piecewise value).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.value_piecewise`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.value_piecewise` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjacent winning periods tie at the proved intersections. Nonpositive rewards give zero.

**Theorem 1.2 (Every legal walk satisfies the finite-horizon upper bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.horizon_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.horizon_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound is the horizon times the candidate value plus the nonnegative initial mark allowance. It is uniform in Alice's initial and final vertices.

**Theorem 1.3 (Nineteen edges are necessary and sufficient).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.shortest_zero_loss_return`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.shortest_zero_loss_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The return begins and ends at P with one final mark. A verified period attains zero and the loss checker excludes all shorter returns.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.horizon_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.shortest_zero_loss_return`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper.value_piecewise`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61FiniteIntermarkCap](../Q61FiniteIntermarkCap.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate](../Q61IncHaltLossCertificate.md)
