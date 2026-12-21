# Compact affine duality for capped readout loss

## Abstract

Compact capped readout loss equals the infimum of its affine bounds.

**Theorem 1.1 (The capped maximum and its affine bounds).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedCompactDual.exists_primal_compact_affine_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedCompactDual.exists_primal_compact_affine_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the carrier be a compact subset of the real line and let the readout be continuous there. A finite cap measure is carried by the same set, and the budget is nonnegative. Addition and removal are nonnegative, the addition is carried by the set, and removal is dominated by the cap. Their equal mass is at most half the budget.

The maximum with equal first moments equals the infimum of the affine bounds. For a given slope, an affine bound holds for the readout difference minus the slope times the moment difference over every feasible pair.

The unused cap yields a compact feasible family whose image in the plane of moment and readout differences is compact and convex. Strictly separating a point above the maximum at zero moment difference gives affine bounds arbitrarily close to the maximum.

When feasible pairs give moment differences of both signs, their chord meets the zero-moment axis at a feasible readout. This orders the corresponding lower and upper constraints on the slope. A slope between these constraints gives a bound equal to the maximum.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedCompactDual.exists_primal_compact_affine_dual`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedAttainment](JointCappedAttainment.md)
