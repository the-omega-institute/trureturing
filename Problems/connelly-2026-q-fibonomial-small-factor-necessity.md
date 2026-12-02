---
slug: connelly-2026-q-fibonomial-small-factor-necessity
bibkey: connelly2026qfibonomial
doi: null
url: https://arxiv.org/html/2605.12822v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Polynomials/QProductNecessityRefutation.result
---

# Connelly–Ito–Martinez–Shevchenko–Yang small-factor necessity

## Problem

For all integers $r\ge2$, $1\le k\le3$ and positive lengths
$a_1,\ldots,a_k,b$, if $[a_1]_q\cdots[a_k]_q[b]_{q^r}$ is weakly unimodal,
then some $a_i$ is divisible by $r$ or
$b\le1+\sum_{i=1}^k\lfloor a_i/r\rfloor$.

Brendan B. Connelly, Ezekiel Ito, Thomas C. Martinez, Olha Shevchenko, and Kacey Yang,
*Unimodality of q-Fibonomial coefficients for small cases* (2026), §5.2,
Conjecture 5.4, state:

> Let $r\geq 2,k\geq 1$ and let $a_{1},\ldots,a_{k},b$ be positive integers. Then if $r\mid a_{i}$ for any $1\leq i\leq k$ or
>
> $$b\leq 1+\sum_{i=1}^{k}\left\lfloor\frac{a_{i}}{r}\right\rfloor,$$
>
> the polynomial $[a_{1}]_{q}\dots[a_{k}]_{q}[b]_{q^{r}}$ is unimodal. Moreover, if $k\leq 3$ or $r\leq 3$, this condition is also necessary.

Corollary 4.3 uses “for some” in its divisibility branch. Unimodality uses weak inequalities with internal zero
coefficients and allows a plateau. [Versioned source](https://arxiv.org/html/2605.12822v1#S5.Thmtheorem4)

## Motivation

Necessity with a bound on the factor count survives the counterexample to the
uniform stride bound. The latter uses $k=6$, $r=3$, all $a_i=2$, and $b=2$.
The source's own $k=r=4$ example lies outside both alternatives of the
necessity premise.

## Gap

Proposition 5.3 covers $k=1$, and Proposition 4.5 covers $k=2,r=2$.
This leaves $k=2,r\ge3$ and $k=3,r\ge2$ in the factor-count restriction.
Pacheco proves sufficiency for all the source parameters. [MathDB submissions](https://mathdb.com/p/374707/unimodality-conjecture-for-products-of-q-analogs)

## Route

If neither alternative holds, pad to three factors with $[1]_q=1$.
These factors add zero to the floor sum and have residue one.
Write the resulting residues in weak order $1\le u\le v\le w<r$ and let $Q$
be the sum of the quotients. Then $b\ge Q+2$. At $N=rQ+u+w-1$ the two
coefficients differ by $[q^{N-1}]P-[q^N]P=\min(u,r-w)>0$.

Pacheco's identity writes $[A]_q[b]_{q^r}$ as
$[A+r(b-1)]_q+q^r[A-r]_q[b-1]_{q^r}$ when $A>r$ and $b\ge2$.
In the product the first summand contributes equally at both inspected
indices. The second reduces the quotient sum and the index by one unit and
one stride, respectively. With all quotients zero, use
$[w]_q+q^w=1+q[w]_q$ and the first two coefficient windows of
$[u]_q[v]_q[b]_{q^r}$. The degree exceeds or equals $2N$ because its difference
from $2N$ is $(v-u)+(r-w-1)+r(b-Q-2)$. Reflection about the degree midpoint
turns the early drop into a later rise.

## Falsifier

A weakly unimodal product in the quantified restriction with no divisible
length and with $b\ge2+\sum_i\lfloor a_i/r\rfloor$ refutes the target.

## Evidence

The target is preregistered in [issue #35926](https://github.com/the-omega-institute/trureturing/issues/35926).
Its formal statement is in [QProductSmallNecessity.lean](../D5/S3/Combinatorics/Polynomials/QProductSmallNecessity.lean).
The [Library note](../Library/notes/connelly2026qfibonomial.md) identifies the
versioned source. DataCite registers the arXiv DOI and lists the same
authors in the same order. [DataCite record](https://api.datacite.org/dois/10.48550/arXiv.2605.12822)

## Triage

### What the settlement shows

- **Proved in the source.** The one-factor family and the two-factor family
  at stride two follow from Propositions 5.3 and 4.5, respectively.
- **Proved.** The two missing ranges follow from the quotient reduction and
  coefficient reflection in
  `D5/S3/Combinatorics/Polynomials/QProductSmallNecessity.result`.
- **Proved refutation.** The universal stride-at-most-three claim fails even
  though its factor-count restriction survives.
  [Frozen result](../D5/S0/Certificates/Polynomials/QProductNecessityRefutation.lean)
- **Open here.** This argument leaves individual classifications for
  $k\ge4$ and $2\le r\le3$ beyond the known counterexample, and it leaves
  the source's other $q$-Fibonomial unimodality questions as stated.

## ASSUMED-UNVERIFIED

The literature search bounds the stated missing ranges to the sources it
covered. Historical priority beyond those sources is unverified.
