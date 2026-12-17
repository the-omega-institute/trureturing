---
slug: mane-2026-negative-index-fibonacci-upper-bound
bibkey: mane2026vanishing
doi: null
url: https://arxiv.org/abs/2507.11596v4
triage: theorem
motivation_gids:
  - D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.result
---

# Mane’s negative-index Fibonacci root-amplitude upper bound

## Problem

The upper-bound clause of S. R. Mane’s Conjecture 6.6 in *Identically
vanishing k-generalized Fibonacci polynomials* states that

$$
\forall k\in\mathbb N,\ \forall n\in\mathbb Z,\qquad
k\ge3\ \land\ n<0\ \Longrightarrow\
\zeta_{n,k}\le\left\lfloor\frac{|n|}{k}\right\rfloor.
$$

For $x\ne0$, the factorization $\mathcal F_{n,k}(x)=x^{r_{n,k}}P_{n,k}(x^k)$
in (5.1) makes the source equation $P_{n,k}(x^k)=0$ equivalent to
$\mathcal F_{n,k}(x)=0$. For a nonzero polynomial with at least one
nonzero complex root, $\zeta_{n,k}$ is the maximum of $|x|^k$ over those
roots. Mane sets
$\zeta_{n,k}=0$ for the zero polynomial and for polynomials with no nonzero
roots. [Mane, arXiv:2507.11596v5, (5.1)](https://arxiv.org/html/2507.11596v5#S5.E1) · [§6 and Conjecture 6.6](https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6)

Equations (1.2)–(1.3) and the initial values give

$$
\mathcal F_{n,k}(x)=\sum_{j=1}^{k}x^{k-j}\mathcal F_{n-j,k}(x),\qquad
\mathcal F_{1,k}=1,\qquad \mathcal F_{n,k}=0\quad (-(k-2)\le n\le0).
$$

## Motivation

The attainment refutation gives $\zeta_{-15,3}<5$ at the nondegenerate
witness $k=3$, $n=-15$. The upper-bound question asks whether the same
floor bounds every negative index, across all remainder classes.
[Upper bound #43471](https://github.com/the-omega-institute/trureturing/issues/43471) · [Attainment #14674](https://github.com/the-omega-institute/trureturing/issues/14674)

## Gap

The exact factorization in Conjecture 6.4 supplies the amplitude
at $n=-sk$ for $2\le s\le k+1$. In the notation $1-n=hk+r$, Mane v5
reports that Ma and Zhang proved $\zeta_{n,k}=h/r$ for $1\le r<k$
and $1+r\le h\le k+r$, and $\zeta_{n,k}<h/r$ for $h=k+r+1$ in
those positive remainder classes. The upper-bound clause covers every
$n<0$, including $r=0$ and quotients beyond these ranges.
[Factorization #14688](https://github.com/the-omega-institute/trureturing/issues/14688) · [Mane v5, §8.5](https://arxiv.org/html/2507.11596v5#S8.SS5)

## Route

Write $m=1-n=hk+r$ with $0\le r<k$. Since $|n|=m-1$, the floor is $h$
when $r>0$ and $h-1$ when $r=0$. In Lean, the integer polynomial
`F k n` is `a k (1-n).toNat`, where $a_k(m)=\mathcal F_{1-m,k}$.
Evaluation at a complex root maps the coefficients from $\mathbb Z$ to
$\mathbb C$. The theorem takes the quotient `n.natAbs / k` in $\mathbb N$
before casting it to $\mathbb R$, giving the source floor.

With $B=1+x^k$, the backward recurrence gives the formal series

$$
\sum_{m\ge0}a_k(m)(x)u^m
=\frac{1-x^ku^k}{1-Bu^k+xu^{k+1}}
=1+u^k(1-xu)\sum_{\ell\ge0}(Bu^k-xu^{k+1})^\ell .
$$

Coefficient extraction gives the zero polynomial when $h<r$, the
monomial $(-x)^r$ when $h=r$, and the constant one at $(h,r)=(1,0)$.
In the remaining cases the floor is positive, so a root with $x^k=-1$
has amplitude one and satisfies the bound.

For $r<h$, $x\ne0$ and $t=x^k\ne-1$, put $z=-1/t$. Pairing the binomial
contributions to the coefficient of $u^{hk+r}$ gives

$$
(1+t)a_k(hk+r)(x)=(-x)^r\binom hr(-t)(1+t)^{h-r} f(z),
$$

where

$$
f(z)=z-\frac rh+
\sum_{\substack{1\le i<h\\r+ki\le h-i}}
\frac{\binom{h-i}{r+ki}}{\binom hr}
\frac{z^{ki}\bigl(z-(r+ki)/(h-i)\bigr)}{(1-z)^{ki+i}}.
$$

The prefactors on both sides are nonzero in this range, so the
polynomial root equation is equivalent to $f(z)=0$.

For $1\le r<h$, set $R=1/h$. On $|z|\le R$, the norm of the derivative
of the $i$th summand is at most
$1/(ki-1)!+2/(ki)!+1/(ki+1)!$. The first majorant is at most $7/8$ and
each successive majorant is at most $1/60$ of the previous one. Thus
$|f'(z)-1|\le105/118$. At $R$, the affine term is nonpositive and
each summand is nonpositive because $(r+ki)/(h-i)\ge R$. Integrating
the derivative of $f(z)-z$ along segments shows that $f$ is injective
on the closed disk. Since $f(\bar z)=\overline{f(z)}$, a zero there is
real. The same derivative bound implies that $f$ is strictly increasing
on the real diameter. A zero in the open disk would force $f(R)>0$,
so a reciprocal root must satisfy $|z|\ge1/h$.

For $r=0$ and $h\ge2$, write $f(z)=z(1+E(z))$, where the positive-index
terms of $E$ are the displayed summands with one power of $z$ removed.
If $h=2$, the sum is empty. On $|z|\le1/(h-1)$, each term is bounded
in norm by $1/(ki-1)!+1/(ki)!$. The first majorant is at most $2/3$
and the successive ratios are at most $1/60$, giving $|E(z)|\le40/59<1$.
The factor $1+E(z)$ has no zero on this closed disk. Since a reciprocal
root has $z\ne0$, this gives the required $|z|\ge1/(h-1)$.

As $|z|=1/|x|^k$, the disk estimates bound the amplitude of each nonzero
root of a nonzero polynomial. The Lean definition `amplitude` assigns
zero explicitly to the zero polynomial. It otherwise takes the real
supremum of the nonzero-root amplitude set. A nonempty such set is finite
and its supremum is its maximum. The empty set has real supremum zero.

## Falsifier

A nonzero complex root of a nonzero source polynomial with
$|x|^k>\lfloor |n|/k\rfloor$ for $k\ge3$ and $n<0$ would refute the
bound. A discrepancy in the root equation, either disk estimate, or
the zero-amplitude convention would invalidate the corresponding step.

## Evidence

The declaration GID is
`D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.conjecture_6_6_upper_bound`.
The scoped D5 `make lean` build in the shared checkout completed
successfully with 3,002 jobs and compiled the coefficient expansion,
the disk estimates, and the amplitude theorem.
[Lean theorem](../D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.lean) · [Blueprint Scribe](../Blueprint/D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.scribe.cs)

- For $1\le r<h$, `eval_map_eq_zero_iff_reciprocalSum_eq_zero` transfers
  the polynomial root equation and `normalized_ne_zero_of_norm_lt`
  excludes zeros in the open disk of radius $1/h$.
  [Root equation](../D5/S3/Zeros/NegativeIndexFibonacciReciprocal.lean) · [Disk estimate](../D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.lean)
- For $r=0$ and $h\ge2$, `eval_map_eq_zero_iff_zeroRemainder_eq_zero`
  cancels the nonzero reciprocal variable and
  `one_add_zero_remainder_sum_ne_zero` excludes zeros of the remaining
  factor on the closed disk of radius $1/(h-1)$.
  [Root equation](../D5/S3/Zeros/NegativeIndexFibonacciReciprocal.lean) · [Disk estimate](../D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks.lean)

## Triage

The compiled theorem proves the upper-bound clause for every $k\ge3$
and every $n<0$. Universal attainment has its own refutation.
The branch-slope assertions of Conjecture 6.6 and the strict $h/r$
estimate in Conjecture 8.8 are outside this theorem’s scope.
[Attainment dossier](mane-2026-negative-index-fibonacci-root-amplitude.md) · [Mane v5, Conjecture 8.8](https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8)

## ASSUMED-UNVERIFIED

Publication priority for the uniform upper bound has not been verified.
