# Binomial extraction of symmetric crossing coefficients

## Abstract

Binomial extraction of symmetric crossing coefficients

The extraction is due to lexa-ms, C48CrossingCoefficients.lean at 64e8a6e1e7d9952a3fbbaa957c149a787fe2607e.

**Definition 1.1 (The signed binomial power series).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.oneSubPow`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.oneSubPow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an integer exponent r this is the integral binomial series for the rth power of 1−X.

**Definition 1.2 (Binomial weights for grade drops).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.crossingDropWeight`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.crossingDropWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At coordinate h and grade drop s the weight adds the binomial coefficients with upper indices s+(h−3) and s+(h−3)−1 and lower index 2(h−3), with natural-number subtraction.

**Theorem 1.3 (Signed negative binomial coefficients).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.signed_choose_negative`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.signed_choose_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the degree-d binomial coefficient for exponent −(r+1) by (−1) to the dth power gives the ordinary coefficient choosing r from d+r.

**Theorem 1.4 (Every symmetric crossing coordinate is a binomial moment).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.crossing_eq_product_moment`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.crossing_eq_product_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that the product series expands in the terms indexed by i with factor X to the power p−i and (1−X) to the power 2i−6. For 4 ≤ h ≤ p, the coefficient at coordinate h is the weighted sum of product coefficients in degrees d from zero through p−h, using grade drop p−(d+3). The kernel multiplies (1+X) by the (5−2h)th power of (1−X), so the centered contributions from coordinates above h cancel.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.crossingDropWeight`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.crossing_eq_product_moment`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.oneSubPow`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.signed_choose_negative`
