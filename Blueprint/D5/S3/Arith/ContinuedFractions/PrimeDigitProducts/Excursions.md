# Divergent masses and recurrent pair events

## Abstract

Divergent masses and recurrent pair events

**Definition 1.1 (First-pair exceedance).**

$$\forall t: \mathbb{R}, \operatorname{E}\left(t\right)= \{x\in \mathbb{R} | 0< x< 1\land t< \operatorname{X}\left(0, x\right)\}$$

*Formalization.* `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions.firstProductExceedance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

X(j, x) is the product of the prime-selected digits at zero-based indices j and j + 1, viewed as a real number in the inequality.

**Theorem 1.2 (Recurrence along disjoint pairs).**

$$\forall t: \mathbb{N}\to \mathbb{R}, \neg \operatorname{Summable}\left(j\mapsto \operatorname{RealMass}\left(\operatorname{E}\left(\operatorname{t}\left(j\right)\right)\right)\right)\implies \operatorname{AlmostEverywhere}\left(\mu, x\mapsto \operatorname{Frequently}\left(j\mapsto \operatorname{t}\left(j\right)< \operatorname{X}\left(2j, x\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions.ae_gauss_product_frequently_of_mass_divergence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

RealMass is the real-valued evaluation of restricted Lebesgue measure μ. Frequently is the at-top filter on natural indices. The recurrence applies to blocks with first index 2j.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions.ae_gauss_product_frequently_of_mass_divergence`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions.firstProductExceedance`
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits](Digits.md)
