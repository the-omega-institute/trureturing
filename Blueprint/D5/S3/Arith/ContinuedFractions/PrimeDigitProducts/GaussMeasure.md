# Gauss invariance and two-digit cylinders

## Abstract

Gauss invariance and two-digit cylinders

**Theorem 1.1 (Invariance of Gauss measure).**

$$\operatorname{MeasurePreserving}\left(T, G, G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.gauss_measurePreserving` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

T is the Gauss map. The measure G has density 1/((1+x) log 2) on (0, 1) with respect to Lebesgue measure.

**Theorem 1.2 (Comparison with Lebesgue measure).**

$$\forall s, \operatorname{MeasurableSet}\left(s\right)\implies \operatorname{OfReal}\left(\frac{1}{2\log 2}\right)\cdot \operatorname{Lebesgue}\left(s\right)\le \operatorname{G}\left(s\right)\le \operatorname{OfReal}\left(\frac{1}{\log 2}\right)\cdot \operatorname{Lebesgue}\left(s\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.gaussMeasure_lebesgue_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lebesgue(s) is the Lebesgue measure of s restricted to (0, 1). OfReal is the map from the reals to the extended nonnegative reals.

**Theorem 1.3 (Exact volume of a two-digit cylinder).**

$$\forall a,b\in \mathbb{N}, 0< a\land 0< b\implies \operatorname{Volume}\left(\operatorname{C}\left(a, b\right)\right)= \operatorname{OfReal}\left(\frac{1}{q(q+a)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.cylinder_two_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

C(a, b) is the cylinder of the raw digit word [a, b]. Set q = ab + 1 in the real numbers.

**Theorem 1.4 (Two-digit Gauss mass bounds).**

$$\forall a,b\in \mathbb{N}, 0< a\land 0< b\implies \operatorname{OfReal}\left(\frac{1}{(1+\frac{1}{a})\log 2}\cdot \frac{1}{q(q+a)}\right)\le \operatorname{G}\left(\operatorname{C}\left(a, b\right)\right)\le \operatorname{OfReal}\left(\frac{1}{\log 2}\cdot \frac{1}{q(q+a)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.cylinder_two_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here q = ab + 1. On the cylinder, x ≤ 1/a, which gives the stated lower density bound.

**Theorem 1.5 (Mass of a prime-selected digit pair).**

$$\forall a,b\in \mathbb{N}, \operatorname{Prime}\left(a\right)\land \operatorname{Prime}\left(b\right)\implies \operatorname{G}\left(\{x| \operatorname{SelectedDigit}\left(0, x\right)= a\land \operatorname{SelectedDigit}\left(1, x\right)= b\}\right)= \operatorname{G}\left(\operatorname{C}\left(a, b\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.two_prime_event_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

SelectedDigit uses zero-based indices and replaces each nonprime raw digit by zero. G is the Gauss measure and C(a, b) is the raw cylinder.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.cylinder_two_mass`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.cylinder_two_volume`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.gaussMeasure_lebesgue_bounds`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.gauss_measurePreserving`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure.two_prime_event_mass`
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits](Digits.md)
