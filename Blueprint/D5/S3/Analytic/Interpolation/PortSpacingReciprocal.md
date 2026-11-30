# Barycentric moments and reciprocal sums

## Abstract

Barycentric moments and reciprocal sums at arbitrary distinct pole offsets.

For a nonempty finite set of distinct real offsets uⱼ, each barycentric weight wⱼ is the reciprocal of the product of uⱼ−uᵢ over the other offsets. Lagrange interpolation computes their moments and reciprocal readouts. The formulas with a zero normalization mass use Lean's convention that division by zero is zero. The normalization theorems identify when the mass is positive.

**Theorem 1.1 (Moments through the top interpolation degree).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_weight_mul_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_weight_mul_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k below the number of nodes, the weighted sum of uⱼ^k is the top coefficient of the interpolating monomial in that degree range. It is zero below the top degree and one at the top degree.

**Theorem 1.2 (Partial fractions at affine pole offsets).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_div_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_div_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume each b+εuⱼ is nonzero. The sum of wⱼ/(b+εuⱼ) is (−ε)^(card−1) divided by the product of all b+εuⱼ. At ε=0 this follows from the zeroth moment, including the single-node case.

**Theorem 1.3 (Partial fractions with a polynomial numerator).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_mul_eval_div_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_mul_eval_div_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If Q has degree at most card−1, replacing wⱼ by wⱼ Q(−εuⱼ) multiplies the product formula by Q(b). Distinct offsets and nonzero denominators are still required.

**Theorem 1.4 (Zero total residue below the top degree).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_mul_eval_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_mul_eval_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For degrees strictly below card−1, the sum of wⱼ Q(−εuⱼ) vanishes. The coefficient at the top interpolation degree of Q(−εX) vanishes.

**Theorem 1.5 (Normalization of the alternating weights).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d+1 strictly increasing offsets with odd d, the weights are positive on odd indices and negative on even indices, indexed from zero. Their total is zero. Dividing each parity's unsigned weights by the positive odd mass gives two probability laws.

**Theorem 1.6 (Moments of the normalized signed readout).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k≤d the moment of the odd-minus-even normalized weights vanishes below d and is the reciprocal of the odd mass at degree d. The moment identity uses strictly increasing offsets. Odd d ensures a positive normalizer and gives the probability interpretation.

**Theorem 1.7 (A common displacement of the pole offsets).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_shifted_reciprocal`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_shifted_reciprocal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For strictly increasing offsets, replace uⱼ in the denominators by ξ+uⱼ. If all denominators are nonzero, the odd-minus-even readout is (−ε)^d divided by the odd mass and the product of the displaced denominators.

**Theorem 1.8 (Probability laws from positive numerator values).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.prescribed_laws_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.prescribed_laws_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd d, strictly increasing offsets, and degree Q strictly below d, require Q(−εuⱼ)>0 at every node. These factors preserve the parity signs and the strict degree bound balances the two masses. The common mass is positive.

**Theorem 1.9 (The scalar reciprocal difference with a prescribed numerator).**

Lean statement: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.prescribed_laws_reciprocal`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.prescribed_laws_reciprocal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under strict increase, degree Q at most d, and nonzero denominators, the difference is (−ε)^d Q(b) divided by the odd mass and the product of the denominators. The separate normalization theorem gives conditions for reading the weights as probability laws.

## References

- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_moment`
- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_normalized`
- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.limiting_laws_shifted_reciprocal`
- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.prescribed_laws_normalized`
- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.prescribed_laws_reciprocal`
- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_div_affine`
- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_mul_eval_div_affine`
- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_nodalWeight_mul_eval_eq_zero`
- Truth anchor: `D5/S3/Analytic/Interpolation/PortSpacingReciprocal.sum_weight_mul_pow`
