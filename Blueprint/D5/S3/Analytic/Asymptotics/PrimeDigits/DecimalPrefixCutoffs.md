# Cluster intervals and decade equivalents for decimal prime prefixes

## Abstract

The ratio tracks a continuous function of the cutoff significand. Every point in the range is approached along integer cutoffs.

**Theorem 1.1 (Exact image of the mass function).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.image_mass_Icc`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.image_mass_Icc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The mass decreases on the first and last pieces, increases on the middle piece, and has the same value at 1 and 10. Its extreme values occur at the normalized block endpoints. Continuity fills the closed interval between them.

**Theorem 1.2 (Exact cluster sets for the all-primes ratio).**

$$\forall a, k \in \mathbb{N}, 1\leq k \land 10^{k-1}\leq a< 10^{k} \longrightarrow \operatorname{realClusters}\left(primeRatio, a\right)= \operatorname{integerClusters}\left(primeRatio, a\right)= [\frac{1}{9a}, \frac{10}{9(a+1)}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.primeRatio_cluster_sets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The band and the bounded centered moment imply that the ratio approaches the cutoff-dependent mass. For a fixed significand s below ten, round s times 10^j down. For ten use 10^(j + 1) - 1. These integer sequences realize every value in the interval from 1/(9a) through 10/(9(a + 1)) for both real and integer cutoffs.

**Theorem 1.3 (Exact cluster sets with the two-digit denominator).**

$$\forall a, k \in \mathbb{N}, 1\leq k \land 10^{k-1}\leq a< 10^{k} \longrightarrow \operatorname{realClusters}\left(twoDigitPrimeRatio, a\right)= \operatorname{integerClusters}\left(twoDigitPrimeRatio, a\right)= [\frac{1}{9a}, \frac{10}{9(a+1)}]$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.twoDigitPrimeRatio_cluster_sets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each block of positive length the interval is the same with the denominator restricted to primes of length at least two. Its endpoints are distinct. For prefix 10 the limits along 10^j and 11 times 10^j are 1/90 and 10/99. For prefix 99 the endpoints are 1/891 and 1/90.

**Theorem 1.4 (Absolute error at powers of ten).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.primeRatio_absolute_decade_equivalent`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.primeRatio_absolute_decade_equivalent` (`✓ std3`). ∎

*Resolves.* `Problems/hyman-2026-decimal-prime-prefix-rate` (proved) by `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.primeRatio_absolute_decade_equivalent` and `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one` and `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one_ne_zero`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hyman-2026-decimal-prime-prefix-rate","declaration_gid":"D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.primeRatio_absolute_decade_equivalent","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hyman-2026-decimal-prime-prefix-rate","declaration_gid":"D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hyman-2026-decimal-prime-prefix-rate","declaration_gid":"D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one_ne_zero","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

For each two-digit block a from 10 to 99, the all-primes ratio at the inclusive cutoff 10^j has absolute deviation from 1/90 asymptotic to |c_a|/j, with the explicit nonzero coefficient given by the rate module. This answers the decimal prime-prefix rate question in Hyman v1, section 6.1, item 4. The displayed declaration supplies the same absolute equivalent from 1/(9q) for every positive width.

**Theorem 1.5 (Exact inverse-decade rate among primes of length at least two).**

Lean statement: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.twoDigitPrimeRatio_absolute_decade_equivalent`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.twoDigitPrimeRatio_absolute_decade_equivalent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed limit has baseline 1/(9q) with either denominator. The length-two hypothesis sets q = 10, so the absolute deviation from 1/90 is asymptotic to |c|/j at 10^j. For a one-digit block the limit is 1/9.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.image_mass_Icc`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.primeRatio_absolute_decade_equivalent`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.primeRatio_cluster_sets`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.twoDigitPrimeRatio_absolute_decade_equivalent`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs.twoDigitPrimeRatio_cluster_sets`
- Dependency: [D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate](DecimalPrefixRate.md)
