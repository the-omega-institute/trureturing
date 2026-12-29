# The moduli of the thirteenth power

## Abstract

The moduli g with n^13 ≡ n (mod g) for all integers n are the divisors of 2730 = 2*3*5*7*13.

The letter g stands for a natural number and n for an integer. The number 2730 is the product of the primes 2, 3, 5, 7 and 13. Zero divides only zero.

The mathematics belongs to OmegaMath, and the theorem below applies its proofs.

**Theorem 1.1 (The divisors of 2730 and no other moduli).**

$$\left({(\forall g, {(\forall n, \operatorname{divides}\left(g, n^{13} - n\right))} \Leftrightarrow \operatorname{divides}\left(g, 2730\right))} \land {(\forall n, \operatorname{divides}\left(2730, n^{13} - n\right))}\right) \land {(\forall g, {(\forall n, \operatorname{divides}\left(g, n^{13} - n\right))} \Rightarrow g \le 2730)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/EuclideanDivision/ThirteenthPowerModulus.thirteenth_power_moduli` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number g = 0 is included in the equivalence. It fails on both sides.

These are Omega.Arithmetic.PowerThirteen.pow_thirteen_modulus_iff and pow_thirteen_modulus_max.

## References

- Truth anchor: `D5/S3/Arith/EuclideanDivision/ThirteenthPowerModulus.thirteenth_power_moduli`
