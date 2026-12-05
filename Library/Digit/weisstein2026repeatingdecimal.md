---
bibkey: weisstein2026repeatingdecimal
authors: Eric W. Weisstein
year: 2026
title: "Repeating Decimal"
doi: null
url: https://mathworld.wolfram.com/RepeatingDecimal.html
claim: "Rational numbers have finite or repeating decimal expansions; periodic blocks admit rational quotient expressions; for a fraction in lowest terms, the decimal period is the multiplicative order of 10 modulo the denominator with the factors 2 and 5 removed, when this modulus exceeds 1 (a terminating expansion has period 0)."
strata_touched:
  - D5/S3/Arith/RepeatingDecimal/RepeatingDecimalQuotient
  - D5/S3/Arith/RepeatingDecimal/RepeatingDecimalPeriodOrder
license: citation-only
triage: anchor
---

# Repeating decimal and integer long division

MathWorld's entry defines repeating decimals by eventual periodicity, states
that rational numbers have finite or repeating expansions, and discusses
rational conversion. Its bibliography includes Courant and Robbins,
What Is Mathematics?, second edition, section 2.2.4, pages 66–68,
“Rational Numbers and Periodic Decimals”. The cited web entry is the
verified source; the book reference is not an independently checked source.

The formalization implements the classical fractional long-division
algorithm for natural base b, numerator p, and denominator q. It proves
q P(n) + r(n) = b^n p by induction from the recursive integer state.
For b > 1 and p < q, normalized prefixes and the positional digit series
converge to p/q. If q divides b^L - 1, the digits have period L and
(b^L - 1)(p/q) = P(L). The arbitrary-base recursive invariant and its
connection to the real series are the repository's formal bridge; this
entry does not literally state those Lean quantifiers. No mathematical
novelty is claimed.

The entry also states that the decimal period of a rational number in
lowest terms is the multiplicative order of 10 modulo the denominator
after all factors 2 and 5 are removed. The period-order formalization
proves, for natural b and p < q, that the shifts preserving the remainder
stream, and for b > 0 the digit stream, are exactly the multiples of the
multiplicative order of b in ZMod(q / gcd(p, q)), with order 0 meaning
no positive period. When q / gcd(p, q) <= b^m, agreement of the first m
digits after a shift already decides it. The arbitrary base, the unreduced numerator
and the finite digit window are the repository's bridge, not quotations
of the entry. The entry's period is the eventual period of the expansion;
the repository proves statements about pure periods from position 0. For
1/6 = 0.1666... the entry gives period 1, while the repository order is 0
and the streams have no positive pure period. Eventual periods and
preperiods are not formalized in the repository.

## Verified locator

- URL: https://mathworld.wolfram.com/RepeatingDecimal.html
- Scope: definition of repeating decimals, rational expansions, rational
  conversion, and the decimal period as a multiplicative order; the
  recursive bridges are proved in the associated Lean sources.
