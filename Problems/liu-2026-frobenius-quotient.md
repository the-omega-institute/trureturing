---
slug: liu-2026-frobenius-quotient
bibkey: liu2026frobeniusquotients
doi: 10.48550/arXiv.2607.23076
url: https://arxiv.org/abs/2607.23076v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/NumericalSemigroups/LiuFrobeniusQuotient.openProblem11
---

# Liu's Open Problem 1.1 on Frobenius numbers of quotients

## Problem

Feihu Liu asks for a closed-form formula for the Frobenius number of
$\langle a,b\rangle/p$ for positive coprime integers $a,b$ and positive
integer $p$, with explicit attention to $b=a+1$.
[Open Problem 1.1](https://arxiv.org/html/2607.23076v1#S1.Thmtheorem1)

Let $S=\{au+bv:u,v\in\mathbb N_0\}$ and $Q=\{n\in\mathbb N_0:pn\in S\}$.
When $Q$ has a gap, $g(Q)=\max(\mathbb N_0\setminus Q)$ as in Liu's
definition. Extend the value to $-1$ when $Q=\mathbb N_0$, as in
Cabanillas's convention. [Liu, Section 1](https://arxiv.org/html/2607.23076v1#S1)
· [Cabanillas, arXiv:1904.08240v2](https://arxiv.org/pdf/1904.08240v2)

## Motivation

Liu obtains a quadratic quasi-polynomial for each fixed $p≥2$ in
the range of Theorem 1.4. A formula for varying divisors needs a uniform
expression. [Liu, Theorem 1.4](https://arxiv.org/html/2607.23076v1#S1.Thmtheorem4)

## Gap

Liu excludes uniform algebraic relations and finite polynomial or rational
branch families, including the consecutive-generator domain in Theorem 1.5
and Corollary 1.6. Cabanillas gives formulas from continued fractions and
Ostrowski numeration and asks in Section 5.4 for a simpler formula.
[Liu](../Library/Semigroups/liu2026frobeniusquotients.md)
· [Cabanillas](../Library/Semigroups/cabanillas2019twoquotients.md)

## Route

### Formula

Set $K=ab$, $B=2^K$, $X=2B$, and $m=\lfloor(K-1)/p\rfloor$. Define

$$
H=\frac{X^K-1}{(X^a-1)(X^b-1)}-\frac{1}{X-1},
\qquad
T=H\frac{B^{p(m+1)}-1}{B^p-1}.
$$

With $U=\lfloor T/B^{pm}\rfloor$ and $D=U-B\lfloor U/B\rfloor$, the value is

$$
g(Q)=\left\lfloor\frac{\log_2(D+1/2)}{p}\right\rfloor .
$$

For $b=a+1$, take $K=a(a+1)$ and replace $X^b$ by $X^{a+1}$.
This covers every positive $p$, including $p=1$ and the gap-free cases.
For example, $g(\langle5,6\rangle/3)=3$ and $g(\langle5,6\rangle/5)=-1$.

### Proof

Reducing the second coefficient modulo $a$ gives a unique presentation
$au+bv$ with $0\le v<a$ for every element of $S$. Every integer at least
$K$ belongs to $S$. Comparing finite sums of representable integers and
clearing denominators gives $H=\sum_{i\notin S,\ i<K}X^i$ at $X=2B$.
Multiplying by the finite geometric factor gives

$$
T=\sum_{i\notin S,\ i<K}\ \,\sum_{j=0}^{m} 2^i B^{i+pj}.
$$

At each base-$B$ position, a given $i$ contributes at most once, so the
coefficient is at most $B-1$. Position $pm$ retains exactly the gaps
divisible by $p$. In particular, $D=\sum_{n\notin Q}2^{pn}$. If $n_*$ is the
largest gap of $Q$, then $2^{pn_*}\le D\le 2^{pn_*+1}-1$, so the displayed
floor is $n_*$. When $Q=\mathbb N_0$, the digit is zero and the floor is
$\lfloor-1/p\rfloor=-1$.

## Falsifier

A positive coprime pair and positive divisor would falsify the formula if
it returned a value different from the quotient's greatest gap, or if it
returned a value other than minus one on a gap-free quotient.

## Evidence

| Source or formula | Lean |
| --- | --- |
| Positive coprime $a,b$ and positive $p$ | A triple of naturals with three positivity hypotheses and a coprimality hypothesis |
| $Q$ and its greatest gap | `quotient` is the additive submonoid preimage, and `IsGreatest` describes its complement |
| Exact real expression | `realFormula` uses the real floor for $m$ and $U$, the floor-based remainder, and `Real.logb` |
| Gap-free extension | The full-quotient branch requires both the value $-1$ and membership of every natural |
| Executable expression | `formula` uses exact natural division for the common-denominator and geometric factors, extracts the digit with division and remainder, and returns $-1$ at zero or `Nat.log 2 D / p` otherwise |
| Consecutive generators | The same theorem applies because $a$ and $a+1$ are coprime |

The endpoint proves equality of the two expressions and the full greatest-gap
or gap-free statement. [Lean](../D5/S3/Arith/NumericalSemigroups/LiuFrobeniusQuotient.lean)
· [Blueprint](../Blueprint/D5/S3/Arith/NumericalSemigroups/LiuFrobeniusQuotient.md)

## Triage

Theorem. The uniform expression uses powers, floors and a logarithm. The
result concerns expression length. The intermediate integers can be large.

## ASSUMED-UNVERIFIED

Complete later literature and historical priority remain unverified.
