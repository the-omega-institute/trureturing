---
bibkey: chapman2024plengths
authors: "Spencer Chapman, Eli B. Dugan, Shadi Gaskari, Emi Lycan, Sarah Mendoza De La Cruz, Christopher O’Neill, and Vadim Ponomarenko"
year: 2024
title: "Some asymptotic results on p-lengths of factorizations for numerical semigroups and arithmetical congruence monoids"
doi: 10.48550/arXiv.2411.17010
url: https://arxiv.org/abs/2411.17010v1
claim: "Question 3.8 asks for the growth rates of maximal factorization support, minimal ordinary length, and minimal largest atom multiplicity along powers of a fixed nonunit in a singular arithmetical congruence monoid."
strata_touched:
  - D5/S3/Factorization/ExponentCoordinates/PrimeExponentBijection
license: citation-only
triage: anchor
---

# Extremal factorization lengths in singular arithmetical congruence monoids

## Locator

The quoted text and numbering use arXiv:2411.17010v1, submitted on
26 November 2024. The DOI identifies the arXiv preprint. The *Houston Journal
of Mathematics* lists the article in volume 50, no. 3 (issue labeled 2024),
pp. 509–523. [arXiv v1](https://arxiv.org/abs/2411.17010v1) ·
[DOI](https://doi.org/10.48550/arXiv.2411.17010) ·
[Journal issue](https://www.math.uh.edu/~hjm/Vol50-3.html)

## Question 3.8

> Given a singular ACM \(M_{a,b}\) and \(x\in M_{a,b}\) with \(x>1\), determine the asymptotic behavior of \(\ell_0^M(x^n)\), \(\ell_1^m(x^n)\), and \(\ell_\infty^m(x^n)\) as functions of \(n\).

[Printed p. 11](https://arxiv.org/pdf/2411.17010v1#page=11)

An arithmetical congruence monoid is \(M_{a,b}=\{1\}\cup\{y\ge1:y\equiv a\pmod b\}\)
under multiplication for positive integers \(a,b\) with \(a^2\equiv a\pmod b\).
In normalized representatives \(1\le a\le b\), singular means \(a\ne1\),
equivalently \(\gcd(a,b)>1\). The superscripts \(M\) and \(m\) denote the
maximum and minimum over factorizations into atoms. The three quantities in
the question optimize, respectively, the number of distinct atoms, the sum
of their multiplicities, and the largest multiplicity. Section 3 asks for
growth rates as the positive integer \(n\) increases with \(x\) fixed.
[ACM definition, p. 1](https://arxiv.org/pdf/2411.17010v1#page=1) ·
[Extrema, pp. 8–9](https://arxiv.org/pdf/2411.17010v1#page=8)

## Results preceding the question

- Theorem 3.1 gives \(\ell_1^M(x^n),\ell_\infty^M(x^n)\in\Theta(n)\) and
  \(\ell_0^m(x^n)\in\Theta(1)\) for every ACM and fixed \(x>1\).
  Theorem 3.2 gives the three extrema in
  Question 3.8 for regular ACMs, with both minima linear and maximal support
  bounded. [Theorems 3.1–3.2, pp. 8–9](https://arxiv.org/pdf/2411.17010v1#page=8)
- Example 3.3 gives bounded minima in \(M_{6,6}\) because every reducible
  element is a product of two atoms. Lemma 3.4 describes the atoms of
  \(M_{4,6}\) supported on \(\{2,5,7\}\). An atom \(2^u5^v7^w\) in this
  family has \(u=2,v=0\) or \(u=1\) with \(v\) odd, and every such triple
  of nonnegative exponents gives an atom. Theorem 3.5 gives
  \(\ell_1^m(x^n),\ell_\infty^m(x^n)\in\Theta(n)\) for fixed
  \(x=2^u5^v7^w\in M_{4,6}\) with \(u\ge1\).
  [Example 3.3, Lemma 3.4 and Theorem 3.5, pp. 9–10](https://arxiv.org/pdf/2411.17010v1#page=9)
- Propositions 3.6 and 3.7 give \(\ell_0^M(x^n)\in\Theta(n^{1/2})\) for
  \(x=28\) and \(x=40\), and \(\ell_0^M(x^n)\in\Theta(n^{2/3})\) for
  \(x=70\), all in \(M_{4,6}\).
  [Propositions 3.6–3.7, pp. 10–11](https://arxiv.org/pdf/2411.17010v1#page=10)

## Earlier results on singular monoids

- For a local ACM with \(\gcd(a,b)=p^k\), the proof of Banister, Chaika,
  Chapman, and Meyerson’s Theorem 2.4(1) bounds every atom’s \(p\)-adic
  valuation between \(k\) and \(k+t-1\), where \(t\) is the least positive
  integer with \(p^t\in M_{a,b}\). Since the valuation of \(x^n\) is
  \(n v_p(x)\), the bounds imply \(\ell_1^m(x^n)\in\Theta(n)\) for each
  fixed nonunit \(x\).
  [*On the arithmetic of arithmetical congruence monoids*, pp. 110–111](https://www.impan.pl/shop/publication/transaction/download/product/87241?download.pdf) ·
  [DOI](https://doi.org/10.4064/cm108-1-9)
- For a global ACM, where \(\gcd(a,b)\) has at least two distinct prime
  divisors, Baginski, Chapman, and Schaeffer construct atoms that remain
  irreducible under multiplication by powers of a specified prime raised
  to its order modulo \(b/\gcd(a,b)\). Theorem 4.2 uses such an atom to bound
  the minimum ordinary length uniformly over all nonunits. This also bounds
  the minimum largest multiplicity, since the largest multiplicity is at
  most the length in each factorization. Both minima are therefore
  \(\Theta(1)\) along powers of each fixed nonunit in a global ACM.
  [*On the Delta set of a singular arithmetical congruence monoid*, pp. 55–56](https://www.numdam.org/item/JTNB_2008__20_1_45_0.pdf#page=12)
