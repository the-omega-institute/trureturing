---
slug: oeis-a229049-exact-constant
bibkey: phuc2026a229049
doi: null
url: https://oeis.org/A229049
triage: theorem
motivation_gids:
  - D5/S3/AnalyticClosure/OeisA229049ExactConstant.result
---

# The exact leading constant of OEIS A229049

## Problem

For each natural $n$, let $a_n=\sum_{k=0}^{n}\prod_{j=0}^{5}\binom{n+jk}{k}$.
There is a unique real $d>1$ with $(d-1)^6-46656d^5=0$. There is a unique
positive real root $r$ of
$231928233984r^{12}-43486543872r^{10}-43694161920r^8+8414167040r^6+1199808000r^4+521166720r^2-141420761$.
For every pair satisfying the two root conditions,
$n^{5/2}a_n/d^n\to r/\pi^{5/2}$ as $n$ tends to infinity through all natural indices.

## Motivation

The six binomial coefficients have a common summation index and their upper
arguments move with that index. The leading constant depends on their joint
concentration in a single window about the saddle.

## Gap

OEIS revision 27 gives the growth equation and leading scale in Vaclav
Kotesovec's formula. Le Duy Phuc conjectures the exact value of the constant
from a positive algebraic root. The preregistration gives the bounded
prior-proof search for that clause. [OEIS revision history](https://oeis.org/history?seq=A229049) · [Issue #35817](https://github.com/the-omega-institute/trureturing/issues/35817)

## Route

The reciprocal growth equation is strictly decreasing on $[0,1]$ and its
endpoints have opposite signs. At $x=(d-1)/(d+5)$, the six binomial probability
weights telescope to $d^{-n}$. The first mass dominates the product in the
tail outside $|k-nx|\le n^{7/12}$. The six moving local Gaussian estimates
give a uniform weighted error inside the window, and summing the Gaussian
gives the limit. With $u=1/x$, the square of the limit scaled by $\pi^{5/2}$
is $u^3(u+5)^2/192$. Exact polynomial division by $(u-1)(u+5)^5-1$
identifies the root, and a fractional linear change of variable proves
uniqueness on the positive branch.

## Falsifier

Changing a factor or an endpoint, replacing either root condition, changing
a polynomial coefficient, or restricting the limit to a subsequence
breaks fidelity to the claim. A prior proof of the same assertion
supersedes the bounded literature finding.

## Evidence

The settling declaration is `D5/S3/AnalyticClosure/OeisA229049ExactConstant.result`.
The proof uses the frozen moving binomial estimates from
`D5/S3/AnalyticClosure/OeisA082489ExactConstant` and applies the binomial
tail bound and Gaussian lattice-sum limit from
`D5/S3/AnalyticClosure/BinomialLocalGaussian`. The source-bound Reg
registration validates the four information-escape slots for the theorem.

## Triage

Tier 1 external OEIS conjecture. The admission basis is
`open-problem-resolution` under the bounded literature qualification.

- **Proved.** The six-factor sum has the stated leading constant through
  all natural indices, with the unique growth root $d>1$ and the unique
  constant root $r>0$. A finite telescoping identity gives the common
  binomial weights, a weighted Gaussian sum gives the limit, and the
  saddle equation identifies its algebraic value.
- **Outside the settlement.** Peter Bala's separate integrality assertion
  for the coefficients of $\exp(\sum_{n\ge1}a_n x^n/n)$ remains unresolved
  in this dossier. [Pinned OEIS entry](https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A229/A229049.seq)

## ASSUMED-UNVERIFIED

Worldwide literature completeness and priority are unverified.
