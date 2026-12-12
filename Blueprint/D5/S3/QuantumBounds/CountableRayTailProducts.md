# Countable ray overlap tails

## Abstract

Squared Fubini–Study angles classify positive tails of countable product-ray overlaps.

**Theorem 1.1 (A positive amplitude tail).**

Lean statement: `D5/S3/QuantumBounds/CountableRayTailProducts.exists_ray_tailProduct_pos_iff_summable_fsAngle_sq`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CountableRayTailProducts.exists_ray_tailProduct_pos_iff_summable_fsAngle_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two sequences of unit vectors in a complex inner product space. Each site has overlap modulus r between zero and one and Fubini–Study angle arccos r. Some tail of the overlap products has positive limit exactly when the squared angles are summable.

On the principal angle interval, the square of the angle lies between 1 minus r squared and that deficit times the square of pi over two. The amplitude deficits and squared angles therefore have the same summability threshold. Apply the existing positive-tail criterion.

**Theorem 1.2 (A positive Born fidelity tail).**

Lean statement: `D5/S3/QuantumBounds/CountableRayTailProducts.exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CountableRayTailProducts.exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each finite Born fidelity product is the square of the corresponding amplitude product. The limits preserve this identity. Either tail is positive exactly when the other is positive, so existence of a positive Born fidelity tail also characterizes summability of the squared angles.

**Theorem 1.3 (Zero overlaps and the cutoff).**

Lean statement: `D5/S3/QuantumBounds/CountableRayTailProducts.tailProduct_pos_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CountableRayTailProducts.tailProduct_pos_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the overlap factors lie in the interval from zero to one. At a specified cutoff, the tail is positive exactly when the squared-angle series converges and every factor from the cutoff onwards is nonzero. Finitely many zero overlaps can be passed by choosing a cutoff beyond the last one when the series converges.

## References

- Truth anchor: `D5/S3/QuantumBounds/CountableRayTailProducts.exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq`
- Truth anchor: `D5/S3/QuantumBounds/CountableRayTailProducts.exists_ray_tailProduct_pos_iff_summable_fsAngle_sq`
- Truth anchor: `D5/S3/QuantumBounds/CountableRayTailProducts.tailProduct_pos_iff`
- Dependency: [D5/S3/QuantumBounds/FubiniStudyRecordTime](FubiniStudyRecordTime.md)
