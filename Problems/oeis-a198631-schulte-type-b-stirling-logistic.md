---
slug: oeis-a198631-schulte-type-b-stirling-logistic
bibkey: schulte2024a198631
doi: null
url: https://oeis.org/A198631
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/BinomialBases/MonicAnnihilatorStirlingTransform.connection
---

# Schulte's type-B Stirling identity and reduced rational pair

## Problem

Werner Schulte's FORMULA in revision 90 of OEIS A198631 gives the following
assertion. [OEIS A198631](https://oeis.org/A198631)

> Conjecture: r(n) = Sum_{k=0..n} A001147(k) * A039755(n, k) * (-1)^k / (k+1) where r(n) = a(n) / A006519(n+1) = (n!) * ([x^n] (2 / (1 + exp(-x)))), for n >= 0. - _Werner Schulte_, Feb 16 2024

There exists exactly one rational formal power series $L\in\mathbb Q[[x]]$ satisfying
$(1+\exp(-x))L=1$. For every such $L$ and every $n\in\mathbb N$, set

$$
r_n=n![x^n](2L),\qquad
a_n=\operatorname{num}(n![x^n]L),\qquad q_n=2^{v_2(n+1)}.
$$

Here $\operatorname{num}$ and $\operatorname{den}$ are the signed numerator
and positive denominator in lowest terms. The type-B Stirling triangle $T(n,k)$ is A039755,
with row zero $T(0,k)=\delta_{0k}$, zero entries outside $0\le k\le n$,
and recurrence $T(n+1,k)=T(n,k-1)+(2k+1)T(n,k)$ for $k\ge0$.
Put $d_k=\prod_{j=1}^k(2j-1)$, with $d_0=1$ (A001147). Then

$$
\sum_{k=0}^n \frac{(-1)^k d_k T(n,k)}{k+1}=r_n,\qquad
r_n=\frac{a_n}{q_n},\qquad
\operatorname{num}(r_n)=a_n,\qquad
\operatorname{den}(r_n)=q_n.
$$

The first equality uses the canonical embedding of $r_n$ into $\mathbb C$
because the Newton connection coefficients are complex-valued. The second
equality is in $\mathbb Q$. The divisor $q_n$ is A006519 at the positive
index $n+1$.

## Motivation

The monic Newton connection at parameters $1,2$ gives the power-to-Newton
coefficients $T(n,k)$. Evaluating its finite rows against the doubled
logistic moments links this triangle to the coefficients in the FORMULA.
Dyadicity and an exact valuation link those doubled moments to the signed
numerators of the undoubled coefficients in the NAME field.

## Gap

The exact assertion combines uniqueness of the logistic series with the
weighted evaluation, rational normalization, and reduced pair for every
natural index. Sagan and Swanson give the established column
exponential generating function
$\sum_{n\ge0}T(n,k)x^n/n!=\exp(x)(\exp(2x)-1)^k/(2^k k!)$
in the theorem labelled `egf:thm`, part (a). The evaluation here uses the
Newton connection for that triangle. Classical von Staudt–Clausen supplies
the Bernoulli valuation at 2. The logistic denominator calculation combines
it with a separate recurrence for the doubled coefficients.
[Sagan–Swanson, arXiv:2205.14078](https://arxiv.org/abs/2205.14078)

## Route

1. The factor $1+\exp(-x)$ has constant coefficient 2, so its inverse in
   $\mathbb Q[[x]]$ supplies $L$. Cancelling this nonzero factor between
   two solutions gives uniqueness. Write $E=\exp(x)$ and $F=2L$. The defining
   equation gives $(1+E)F=2E$ and $(E^2-1)F=2(E^2-E)$.
2. The coefficient map from $\mathbb Q$ to $\mathbb C$ preserves the ring
   operations, rescaling and the exponential series, so it transports the
   second identity. Coefficient extraction commutes with that map. On
   complex polynomials let $\mu(X^n)=r_n$ by the canonical embedding and
   extend linearly. The binomial theorem and the transported identity
   give $\mu(p(X+2)-p(X))=2(p(2)-p(1))$. The monic Newton polynomials
   $P_k(X)=\prod_{j=0}^{k-1}(X-(2j+1))$ satisfy
   $P_{k+1}(X+2)-P_{k+1}(X)=2(k+1)P_k(X)$.
   Since $P_{k+1}(1)=0$ and $P_{k+1}(2)=(-1)^k d_k$,
   $\mu(P_k)=(-1)^k d_k/(k+1)$. Applying $\mu$ to the Newton expansion of
   $X^n$ proves the finite transform identity.
3. Over $\mathbb Q$, extracting coefficients from $(1+E)F=2E$ gives
   $r_n=1-\tfrac12\sum_{j=0}^{n-1}\binom nj r_j$, with an empty sum at zero.
   Induction gives dyadic reduced denominators. For the Bernoulli series
   $B=\sum_{m\ge0}B_m x^m/m!$, use $B(E-1)=x$ and its rescaling at $2x$.
   The coefficient of $x$ in $E^2-1$ is 2, so this series is nonzero.
   Multiplication and cancellation of $E^2-1$ give
   $xF=2x-2B(x)+2B(2x)$. Consequently
   $r_n=2(2^{n+1}-1)B_{n+1}/(n+1)$ for $n>0$.
4. At odd $n$, `Bernoulli.padicValRat_bernoulli` gives $v_2(B_{n+1})=-1$.
   The factor $2^{n+1}-1$ is odd, hence $v_2(r_n)=-v_2(n+1)$. Dyadicity
   gives the exact reduced denominator $q_n$. The numerator is odd, so
   halving $r_n$ preserves it and gives $a_n$. At $n=0$ the recurrence
   gives $r_0=1$ and the undoubled coefficient is $1/2$, so the reduced
   pair is $(a_0,q_0)=(1,1)$. At positive even $n$, $B_{n+1}=0$ gives
   $r_n=a_n=0$ and the oddness of $n+1$ gives $q_n=1$. The reduced pair
   of zero is $(0,1)$.

## Falsifier

An index where the finite sum differs from $r_n$, where $r_n$ differs
from $a_n/q_n$, or where its reduced pair differs from $(a_n,q_n)$
would refute the corresponding equality. The coefficients for these
comparisons are determined by the defining equation, whose left factor is a unit.

## Evidence

The Lean declaration
`D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic.result : claim`
has the unique-existence conjunct and all four equalities for every satisfying series
and every natural index. The source definitions use `IsSourceSeries`,
`weightedSum` and `sourceDenominator`, with the factorial-scaled
coefficients and both `Rat.num` and `Rat.den` spelled out in `claim`.
[Issue #23776](https://github.com/the-omega-institute/trureturing/issues/23776)

## Triage

Tier 1 named external conjecture in the OEIS FORMULA field. The theorem
addresses the full weighted identity and rational normalization for the
given type-B triangle and determines the reduced pair of every doubled coefficient.

## ASSUMED-UNVERIFIED

The literature screen in issue #23776 is partial. The absence of an
independent settlement and historical priority remain unverified.
[Issue #23776](https://github.com/the-omega-institute/trureturing/issues/23776)
