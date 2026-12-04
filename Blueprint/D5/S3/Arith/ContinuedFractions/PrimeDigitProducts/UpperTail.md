# Fixed upper tail for the adjacent-product sum

## Abstract

Fixed upper tail for the adjacent-product sum

**Theorem 1.1 (Eventual tail with an explicit margin).**

$$\operatorname{Eventually}\left(n\mapsto \operatorname{Mass}\left(\{x| 400< \frac{\operatorname{S}\left(n, x\right)}{\operatorname{A}\left(n\right)}\}\right)+ \operatorname{OfReal}\left(\frac{1}{4}\right)< \operatorname{Mass}\left(\mathbb{R}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/UpperTail.literal_fixed_upper_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Eventually is atTop on natural indices. S(n, x) sums the first n adjacent prime-selected products and A(n) is the positive reference scale. Mass is restricted Lebesgue measure with values in the extended nonnegative reals, and OfReal is the coercion into that type.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/UpperTail.literal_fixed_upper_tail`
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits](Digits.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure](GaussMeasure.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence](MassDivergence.md)
