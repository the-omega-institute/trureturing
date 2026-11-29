# The five cycle bounds for three gauge contrasts

## Abstract

Which inequalities decide whether common offsets can center three gauge readings?

A common shift of all readings leaves their differences unchanged. Fix the third offset at zero and subtract offsets x and y from the first two readings. Six real numbers specify the directed contrasts. In the application these are maxima over the allowed correlated inputs.

**Theorem 1.1 (Feasibility of a common pair of offsets).**

Lean statement: `D5/S3/Quantum/Gauge/ThreeGaugeCycleBounds.canCenter_iff_cycleBounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/ThreeGaugeCycleBounds.canCenter_iff_cycleBounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real target r, a single pair of offsets bounds all six shifted contrasts by r exactly when the sum on each opposite pair is at most 2r and the sum on each directed three-cycle is at most 3r. Adding the inequalities around a cycle cancels its offsets. Conversely, the proof selects x as the maximum of its two lower bounds, then selects y in the same way. The five inequalities ensure both offsets also meet the upper bounds.

## References

- Truth anchor: `D5/S3/Quantum/Gauge/ThreeGaugeCycleBounds.canCenter_iff_cycleBounds`
