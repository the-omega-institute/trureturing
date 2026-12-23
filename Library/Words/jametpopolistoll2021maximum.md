---
bibkey: jametpopolistoll2021maximum
authors: Damien Jamet and Pierre Popoli and Thomas Stoll
year: 2021
title: Maximum order complexity of the sum of digits function in Zeckendorf base and polynomial subsequences
doi: 10.48550/arXiv.2106.09959
claim: The paper gives a lower bound at exponent 1/(2d) for monic natural-preserving integer polynomials of degree d at least two and conjectures a matching upper bound.
strata_touched:
  - D5/S0/Conventions/WDigits
  - D5/S1/Digit/Carry
  - D5/S1/Digit/Normalize
  - D5/S1/Words/Complexity/MorseHedlund
license: citation-only
triage: anchor
---

# Maximum order complexity of the sum of digits function in Zeckendorf base and polynomial subsequences

Definition 1 fixes the finite-prefix polynomial feedback measure and its two constant-history cases. Theorem 2 gives the lower bound for monic integer polynomials of degree at least two mapping the naturals into themselves. Conjecture 3 on p. 18 of arXiv v1 states the two-sided estimate, numbered Conjecture 3.3 in the journal. The Lucas-center argument in journal §2.3, Lemmas 10–12, separates blocks of Zeckendorf digits and uses an offset with a carry to obtain different successors. The square refutation uses a longer agreement interval for that polynomial. [arXiv v1](https://arxiv.org/abs/2106.09959v1) · [Journal DOI](https://doi.org/10.1007/s12095-021-00507-w) · [Problem dossier](../../Problems/zeckendorf-polynomial-maximum-order-complexity.md)

## Related sources

- Thomas Stoll, *The sum of digits of polynomial values in base Fibonacci*, Ramanujan Journal 32 (2013), Proposition 2.5. The relative pattern for the canonical representation of a Lucas multiple translates simultaneously at all centers in its stated range. The Lean proof derives the restricted support and translation property used in the square argument. [DOI](https://doi.org/10.1007/s11139-012-9422-6) · [Author manuscript](https://hal.science/hal-01278548/document)
- Jeffrey Shallit, *The maximum order complexity of the Zeckendorf sum of digits sequence*, §§1–2, Theorem 3 and Corollary 4. The finite-prefix collision criterion applies to the square word. The exact length and limiting slopes in that paper concern the unthinned word and address JPS Conjecture 3.1. [arXiv:2203.10504v1](https://arxiv.org/abs/2203.10504v1)
- Pierre Popoli, thesis, Conjecture V.3.3. The restatement specifies integer polynomials taking nonnegative values on the naturals. [Thesis](https://theses.fr/2022LORR0195/document)

No earlier refutation of the square-indexed claim was found in the examined article, thesis, and bounded citation and title searches. Priority outside those sources remains unverified. [Issue #40245](https://github.com/the-omega-institute/trureturing/issues/40245)
