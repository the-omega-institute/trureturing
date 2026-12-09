# Right Half-plane Polarization

## Abstract

Right Half-plane Polarization

**Definition 1.1 (Diagonal polynomial).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.diagonal`

*Formalization.* `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.diagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The kth coefficient of the diagonal sum is c_k times choose(n,k), for k from zero to n.

**Theorem 1.2 (Coefficient readout).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.coeff_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.coeff_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking the kth coefficient yields c_k times choose(n,k), including k>n where the binomial coefficient vanishes.

**Theorem 1.3 (Two-family nonvanishing).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.sum_mul_esymm_ne_zero_of_nonpos_real_roots`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.sum_mul_esymm_ne_zero_of_nonpos_real_roots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If both multisets have entries of positive real part and every zero of the collapsed diagonal polynomial is real nonpositive, the weighted sum of products of equally indexed elementary symmetric functions does not vanish. The proof polarizes each multiset independently and uses the exclusion of the nonpositive real axis by the product of two numbers of positive real part.

## References

- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.coeff_diagonal`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.diagonal`
- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization.sum_mul_esymm_ne_zero_of_nonpos_real_roots`
