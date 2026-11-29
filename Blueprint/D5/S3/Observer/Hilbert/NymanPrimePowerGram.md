# Weighted Nyman coercivity on powers of one prime

## Abstract

Nyman coefficients supported on powers of one prime satisfy an exponent-independent lower bound.

Let T_N c be the sum of c_i fract(1/(i*x)) for 1 <= i <= N, with squared norm in complex L2 of the positive half-line with Lebesgue measure. Fix a prime p and assume every positive index i with c_i nonzero is a power of p. The support can include the index 1, and N can be zero.

**Theorem 1.1 (Coefficient control from the actual synthesis).**

$$\sum_{i=1}^{N}\lvert \frac{c_{i}}{i}\rvert^{2}\le5(1+\frac{1}{p})^{2}\Vert T_{N}c\Vert^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanPrimePowerGram.prime_power_weighted_gram_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sample the normalized divisor jump at the indices p^a, beginning at p^0=1. Write y_a for this sample and put y_(-1)=0. The difference y_a-y_(a-1)/p recovers c_(p^a)/p^a. At a positive exponent the two divisor masks retain the same powers through a-1, leaving the single coefficient at exponent a.

The squared norm of the shifted finite sample is at most that of the original sample. The difference has norm at most 1+1/p times the norm of the original sample. The sampled indices are distinct, so their squared sum is bounded by the complete jump energy. Balazard's dual vector bound controls the latter by five times the squared synthesis norm.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanPrimePowerGram.prime_power_weighted_gram_lower`
- Dependency: [D5/S3/Observer/Hilbert/BalazardReciprocalCells](BalazardReciprocalCells.md)
