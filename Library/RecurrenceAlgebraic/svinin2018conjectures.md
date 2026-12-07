---
bibkey: svinin2018conjectures
authors: Andrei K. Svinin
year: 2018
title: Conjectures Involving a Generalization of the Sums of Powers of Integers
doi: 10.1080/10586458.2017.1306815
url: https://arxiv.org/abs/1610.05387v2
claim: Conjecture 3.1 equates a shifted odd-power sum over weak tuples with a binomially weighted sum of powers of ordered-tuple totals.
strata_touched:
  - D5/S1/Recurrence/Algebraic/SvininDiscretePolynomialIdentity
license: citation-only
triage: anchor
---

# Svinin's Conjecture 3.1

## Verified locator

Andrei K. Svinin, *Conjectures Involving a Generalization of the Sums of
Powers of Integers*, *Experimental Mathematics* 27(4), 437–443 (2018).
The article appeared online on 5 April 2017. The reported journal
locator is Conjecture 3.1, Eq. (3–2), from the author-uploaded copy.
The independently inspected arXiv v2 gives Conjecture 3.1 as Eq. (3.2)
on printed page 4, using Eqs. (2.1) and (3.1). The earlier version,
*On some class of sums*, gives the same equality and definitions.
[DOI 10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815) · [arXiv v2](https://arxiv.org/abs/1610.05387v2) · [arXiv v1, p. 4](https://arxiv.org/pdf/1610.05387v1#page=4)

## Source statement and established cases

Equation (2.1) defines $C_{r,a}(n)$ as the coefficient of $z^{r+a}$
in $(z+\cdots+z^n)^r$ for $0\le a\le r(n-1)$. Section 2 weights this
coefficient by $(r+a)^{2k+1}$. Section 3 defines
$\widetilde S_{k,j}(n)$ by summing $(\lambda_i-(i-1)n)^{2k+1}$ over
$1\le i\le j$ and all weakly increasing $j$-tuples in $[1,jn]$.
Its $S_{k,j}(n)$ weights the Section 2 sum of length $j-q$ by
$\binom{j(n+1)}q$ for $0\le q<j$. The conjecture asserts equality for
$n,j\ge 1$ and $k\ge 0$. Svinin gives the $j=1$ equality with the
classical odd-power sum and proves $j=2$ using the signed contributions
from the second position. [arXiv v2, Section 3](https://arxiv.org/html/1610.05387v2#S3)

## Related literature and attribution

- A. K. Svinin and S. V. Svinina, «О некоторых обобщениях суммы степеней
  натуральных чисел», *Известия вузов. Математика*, no. 8 (2019), 31–44,
  restate the same conjecture in Section 2.1, Eq. (25), printed p. 38.
  The Russian text describes it as a conjecture and identifies lengths
  $1$ and $2$ there. Remark 4 attributes the motivation to continuous
  limits in work on the Bogoyavlenskii chain. [Math-Net record](https://m.mathnet.ru/ivm9490) · [Russian original](https://doi.org/10.26907/0021-3446-2019-8-31-44) · [English translation](https://doi.org/10.3103/S1066369X19080048)
- Svinin and Svinina's *Bernoulli numbers and sums of powers of integers
  of higher order* recalls the identity as Eq. (3.3) and gives Bernoulli
  formulas for the ordered sums. Its even-exponent extension uses the
  folded positive-base coefficients. Svinin's separate arXiv:1806.07022v1
  gives the same odd-power conjecture as Eq. (3.3) upon putting its tuple
  length equal to $j$ and exponent equal to $2k+1$. The paragraph after
  (3.3) identifies the cases of lengths $1$ and $2$.
  [arXiv:1710.04779v1, Section 3](https://arxiv.org/pdf/1710.04779v1#page=6) · [arXiv:1806.07022v1, Section 3.1](https://arxiv.org/html/1806.07022v1#S3.SS1)
- A. K. Svinin, *Generalization of the Power Sum Arising in the Theory
  of Integrable Hierarchies*, *Journal of Mathematical Sciences* 239(2),
  159–171 (2019), translates *Проблемы математического анализа* 96
  (2019), 43–53. The publisher preview and bibliography identify the
  original issue and cite the conjecture paper. The subscription preview
  was the available text for this article. The exact treatment of
  Conjecture 3.1 remains unverified in both editions.
  [Subscription article](https://doi.org/10.1007/s10958-019-04299-6) · [zbMATH](https://zbmath.org/1416.37064)
- At $n=1$, Svinin gives Eq. (4.1) and the half-sum comparison in
  the paragraph below it. The right side is
  $\sum_{q=0}^{j-1}\binom{2j}{q}(j-q)^{2k+1}=\tfrac12 S_{2k+1}(j)$,
  where Tuenter's Eq. (1) defines the unnormalized sum
  $S_{2k+1}(j)=\sum_{q=0}^{2j}\binom{2j}{q}|j-q|^{2k+1}$.
  The terms at $q$ and $2j-q$ are equal and the central term vanishes.
  For $X\sim\operatorname{Bin}(2j,1/2)$, dividing by $2^{2j}$ gives
  $\mathbb E|X-j|^{2k+1}$, so Svinin's right side is
  $2^{2j-1}\mathbb E|X-j|^{2k+1}$. At $j=1,k=0$, the right side is
  $1$, Tuenter's sum is $2$, and the expectation is $1/2$.
  Tuenter gives recurrences and evaluations for the unnormalized sums.
  [Svinin, Eq. (4.1)](https://arxiv.org/pdf/1610.05387v2#page=4) · [Tuenter, Eq. (1) and Section 2](https://arxiv.org/pdf/math/0606080#page=1) · [Journal article](https://doi.org/10.1080/00150517.2002.12428671)

The marked-subset derivation establishes the full odd-power identity
and the signed multiplicity formula. Publication priority remains
unresolved in view of the inaccessible follow-up and the bounded
literature search. The frozen reference in the front matter is the
related discrete-polynomial convolution, which uses different summands.
[Problem and proof](../../Problems/svinin-2018-odd-power-sums-conjecture-3-1.md)
