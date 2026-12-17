# Exact sixth-moment separation of signed reset clocks

## Abstract

Two signed reset controls can cancel the lower moments of an equal-short clock split.

**Theorem 1.1 (Unique simultaneous matching of the second and fourth moments).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction.lower_moments_iff_unique_controls`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction.lower_moments_iff_unique_controls` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pair durations are a and b+d and the triple durations are a, b and d. The second marginal mismatch rate is fixed. The difference of the first marginal and pair rates, together with the excess interior mass of the triple, gives two independent real controls. Expanding the signed radial moments at the four radii and eliminating the second moment determines both controls exactly when 0 < b < a < d.

**Theorem 1.2 (The sixth moment separates all lower-moment matches).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction.sixth_gap_of_equal_lower_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction.sixth_gap_of_equal_lower_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substituting the two denominator-cleared lower-moment equations into the sixth moment leaves the product 32 times the second mismatch rate, b, d, a²−b² and d²−a². Every factor is strictly positive under the stated hypotheses, so the first two even moments cannot determine equality of the full signed reset laws.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction.lower_moments_iff_unique_controls`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/SignedResetMomentObstruction.sixth_gap_of_equal_lower_moments`
