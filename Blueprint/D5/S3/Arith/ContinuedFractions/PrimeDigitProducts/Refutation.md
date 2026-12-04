# The single-digit trim of adjacent prime products

## Abstract

No positive normalization satisfies both limits in the printed Problem 1.

**Definition 1.1 (The existence statement in arXiv v1).**

$$\operatorname{claim}\iff (\exists \sigma: \mathbb{N}\to \mathbb{R}_{>0}, \exists d> 0, \operatorname{InMeasure}\left(n,x\mapsto \frac{\operatorname{S}\left(n, x\right)}{\sigma(n)}, d\right)\land \exists k> 0, \operatorname{AlmostEverywhere}\left(x,n\mapsto \frac{\operatorname{S}\left(n, x\right)-\operatorname{M}\left(n, x\right)}{\sigma(n)}, k\right))$$

*Formalization.* `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.claim` (`✓ std3`).

*Citation.* Gerardo González Robert, Mumtaz Hussain, Benjamin Ward, and Lauren White (2025). *Continued fractions with large prime partial quotients*. DOI: [10.1016/j.jmaa.2026.130827](https://doi.org/10.1016/j.jmaa.2026.130827). URL: <https://arxiv.org/abs/2507.17167v1>.

*Commentary.*

For irrational x in (0, 1), the selected digit equals its continued-fraction digit when prime and equals zero otherwise. S(n, x) sums n adjacent products through the product of selected digits n and n + 1. M(n, x) is the greatest single selected digit among the first n.

InMeasure denotes convergence as n tends to infinity in restricted Lebesgue measure. AlmostEverywhere denotes convergence as n tends to infinity for Lebesgue-almost every x. The two positive real limits d and k are independently quantified.

**Theorem 1.2 (The normalization does not exist).**

$$\neg (\exists \sigma: \mathbb{N}\to \mathbb{R}_{>0}, \exists d> 0, \operatorname{InMeasure}\left(n,x\mapsto \frac{\operatorname{S}\left(n, x\right)}{\sigma(n)}, d\right)\land \exists k> 0, \operatorname{AlmostEverywhere}\left(x,n\mapsto \frac{\operatorname{S}\left(n, x\right)-\operatorname{M}\left(n, x\right)}{\sigma(n)}, k\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/gonzalez-robert-hussain-ward-white-2025-problem-1` (refuted) by `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gonzalez-robert-hussain-ward-white-2025-problem-1","declaration_gid":"D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Gerardo González Robert, Mumtaz Hussain, Benjamin Ward, and Lauren White (2025). *Continued fractions with large prime partial quotients*. DOI: [10.1016/j.jmaa.2026.130827](https://doi.org/10.1016/j.jmaa.2026.130827). URL: <https://arxiv.org/abs/2507.17167v1>.

*Commentary.*

Use the reference scale A(n) = n(log log n)² for n at least three. The fixed upper tail at 400 A(n) has Lebesgue measure at most one quarter eventually. A positive limit d in measure then forces the proposed scale to be at most 800 A(n)/d eventually.

Two-digit cylinder lower bounds and prime reciprocal estimates give a divergent event-mass series at every positive integer multiple of the reference scale. Uniform inverse-branch distortion gives infinitely many such adjacent-product excursions almost surely. A positive adjacent product increases the single-digit-trimmed sum by at least half that product. An almost-sure positive finite limit would instead bound these jumps at the reference scale.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.claim`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.result`
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits](Digits.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions](Excursions.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence](MassDivergence.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/UpperTail](UpperTail.md)
