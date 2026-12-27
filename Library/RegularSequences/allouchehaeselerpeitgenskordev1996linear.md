---
bibkey: allouchehaeselerpeitgenskordev1996linear
authors: J.-P. Allouche; F. von Haeseler; H.-O. Peitgen; G. Skordev
year: 1996
title: "Linear cellular automata, finite automata and Pascal's triangle"
doi: 10.1016/0166-218X(94)00132-W
url: https://webusers.imj-prg.fr/~jean-paul.allouche/ahps96.pdf
claim: "Section 4 defines the m-Fermat property r(X)^m = r(X^m) of a polynomial over a commutative ring and gives two sufficient conditions for it, Lemmas 1 and 2."
strata_touched:
  - D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules
  - D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules
license: citation-only
triage: anchor
---

# Polynomials with r(X)^m = r(X^m)

## Verified locator

[Journal DOI](https://doi.org/10.1016/0166-218X(94)00132-W), Discrete Applied Mathematics 66 (1996), 1–22.
[Author's copy](https://webusers.imj-prg.fr/~jean-paul.allouche/ahps96.pdf), Section 4, pages 6 and 7.
The page numbers below refer to the author's copy.

## Statements used

Let R be a commutative ring with 1. A polynomial r(X) over R has the m-Fermat property when
r(X)^m = r(X^m).

- Lemma 1, page 6. If pR = 0 for a prime p and every coefficient satisfies c^(p^k) = c, then the
  polynomial has the p^k-Fermat property.
- Lemma 2, page 7, and the example after it. For a prime p and any polynomial r(X) over the
  integers modulo p^k, the polynomial r(X)^(p^(k-1)) has the p-Fermat property.
- Section 4 also records that polynomials over the integers modulo m with this property were called
  self-similar polynomials with scaling exponent m in earlier work.

## Relation to the Lean results

`LinearRules.scaleLaw_linearRule_iff` shows that the m-Fermat property of the polynomial of a linear
rule is the commutation of the rule with inflation of configurations. Lemma 1 is the sufficient half
of `LinearRules.scaleLaw_linearRule_iff_coeff`, and Lemma 2 is the sufficient half of
`ResidueLinearRules.scaleLaw_linearRule_zmod_iff_power`, both there for Laurent polynomials in
several variables. The converse statements are not in the inspected section.
