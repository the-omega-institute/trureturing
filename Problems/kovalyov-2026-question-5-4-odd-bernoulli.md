---
slug: kovalyov-2026-question-5-4-odd-bernoulli
bibkey: kovalyov2026exponentialfield
doi: 10.48550/arXiv.2612.01938
url: https://arxiv.org/html/2612.01938v1#S5.Thmtheorem4
triage: theorem
motivation_gids:
  - D5/S3/Analysis/KovalyovOddBernoulli.question_5_4
---

# Kovalyov's Question 5.4 on the finite-fragment Bernoulli inequality

## Problem

For each odd natural number $n$, let $T_2^n$ be the ordered
exponential-field theory EF together with the universal Taylor lower
bounds at the odd indices at most $n$. Question 5.4 asks whether
$$
T_2^n \vdash \forall x > -1\; \forall y > n,\qquad
(1+x)^y \ge \sum_{k=0}^{n} \binom{y}{k} x^k
$$
[Question 5.4](https://arxiv.org/html/2612.01938v1#S5.Thmtheorem4)

### Statement echo

The carrier is an arbitrary ordered field $F$. The exponential is a
strictly increasing function from $F$ onto its positive elements that
takes addition to multiplication. For the positive base $1+x$, the
power is defined by $\exp(y\log(1+x))$. The upper argument $y$ of
$\binom{y}{k}$ belongs to $F$, and the lower argument $k$ belongs to
$\mathbb{N}$. The numerator is the falling product and the denominator
is the field image of $k!$. The strict comparison $y>n$ uses the
field image of $n$, and the sum includes $k=0$ and $k=n$.
[Definitions 2.16–2.18](https://arxiv.org/html/2612.01938v1#S2.Thmtheorem16)

## Motivation

Proposition 3.26 obtains the inequality using all the Taylor axioms.
Question 5.4 asks whether the degree of the binomial bound controls
which Taylor axioms suffice.
[Proposition 3.26](https://arxiv.org/html/2612.01938v1#S3.Thmtheorem26)

## Gap

The finite-fragment assertion is a first-order provability question.
For each fixed odd $n$, it suffices to establish the formula in every
model of the fragment. Non-Archimedean ordered fields occur in that
quantifier. The bounded literature screen is recorded with #43306.
[Issue #43306](https://github.com/the-omega-institute/trureturing/issues/43306)

## Route

Put $z=\log(1+x)$, $w=y-n>0$ and $t=1-\exp(-z)$. Normalize the
binomial sum by the positive factor $(1+x)^n$ to obtain
$$
\sum_{j=0}^n \frac{w(w+1)\cdots(w+j-1)}{j!}\,t^j.
$$
For $z\ne 0$, the normalized sum is strictly less than $E_n(wz)$.
For finite $z$ with nonzero standard part, a real coefficient
comparison transfers by standard part. Infinite logarithms are handled
by coefficient estimates. The negative infinite branch uses the
degree-$n$ Taylor lower bound together with the exponential law.

The normalized gap is
$$
E_n(wz)-\sum_{k=0}^n \frac{(w)^{\overline{k}}}{k!}(1-\exp(-z))^k.
$$
Here $(w)^{\overline{k}}=w(w+1)\cdots(w+k-1)$, with empty product one.
For $1\le j\le n$, the formal coefficient of $w^j$ in the gap has zero
$z$-coefficients through degree $n$. Its degree-$n+1$ coefficient is
$[w^j](w)^{\overline{n+1}}/(n+1)!$. At a nonzero infinitesimal $z$, the
degree-$n$ lower bound controls the error in replacing the actual
exponential by its formal truncation. The actual gap coefficient divided
by the even power $z^{n+1}$ has that positive standard part. Then use
$E_n(wz)\le\exp(wz)$ and restore the positive factor. At $x=0$ both
sides equal one.

## Falsifier

An ordered exponential field satisfying the single degree-$n$ lower
bound and a pair $x>-1$, $y>n$ with
$$
\sum_{k=0}^n\binom{y}{k}x^k>(1+x)^y
$$
would falsify the strengthened result. A model witnessing failure of
the equality characterization would also falsify the strengthened
result. A countermodel to the original question must satisfy every odd
Taylor bound through degree $n$.

## Evidence

The Lean theorem gives the inequality and the equivalence between
equality and $x=0$. Its sole Taylor premise is the universal
degree-$n$ bound. For fixed odd $n$, each $T_2^n$ model satisfies
that premise. First-order completeness yields the asserted derivability.
This last step uses ordinary first-order semantics and completeness in
the exposition.
[Lean source](../D5/S3/Analysis/KovalyovOddBernoulli.lean)

## Triage

The argument settles Question 5.4 using the single degree-$n$ axiom.
The characterization of equality at $x=0$ strengthens the paper's
inequality under the same strict bounds on $x$ and $y$.

## ASSUMED-UNVERIFIED

Literature priority and exhaustive coverage remain unverified beyond
the bounded screen for #43306.
