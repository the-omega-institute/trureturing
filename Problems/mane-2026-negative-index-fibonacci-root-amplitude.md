---
slug: mane-2026-negative-index-fibonacci-root-amplitude
bibkey: mane2026vanishing
doi: null
url: https://arxiv.org/abs/2507.11596v4
triage: theorem
motivation_gids:
  - D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.result
---

# Negative-index generalized Fibonacci root amplitudes

## Problem

In *Identically vanishing k-generalized Fibonacci polynomials*, S. R. Mane
defines $\zeta_{n,k}$ as the maximum of $|x|^k$ over nonzero complex roots
of $\mathcal F_{n,k}$. It is zero for the zero polynomial and when the
nonzero-root set is empty. Conjecture 6.6 gives
$\zeta_{n,k}\le \lfloor |n|/k\rfloor$ for every integer $k\ge3$ and $n<0$.
It also asserts attainment at every $n=-sk$ with $s\ge1$ and describes
the slopes of the remainder branches.
[Mane, arXiv:2507.11596v5, §6](https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6)

Equations (1.2)–(1.3) and the initial values give

$$
\mathcal F_{n,k}(x)=\sum_{j=1}^{k}x^{k-j}\mathcal F_{n-j,k}(x),\qquad
\mathcal F_{1,k}=1,\qquad \mathcal F_{n,k}=0\quad (-(k-2)\le n\le0).
$$

In Lean, $a(k,m)=\mathcal F_{1-m,k}$ and
$F(k,n)=a(k,(1-n).\mathrm{toNat})$. The coefficients are integers and are
mapped to $\mathbb C$ to evaluate the polynomial at a complex root.
The carrier `amplitude` explicitly assigns zero to the zero polynomial.
For other polynomials it takes the real supremum of the image of the
nonzero-root set under $x\mapsto\|x\|^k$. A nonempty such image is finite and
has a maximum. The empty image has real supremum zero.

## Motivation

The upper bound asks how large a nonzero root can be, including at indices
where universal attainment fails. The frozen refutation uses the
nondegenerate witness $\zeta_{-15,3}<5$ at $k=3$, $s=5$. The exact
factorization for $2\le s\le k+1$ supplies roots with $x^k=-s$ in that
range. [Upper bound #43471](https://github.com/the-omega-institute/trureturing/issues/43471) · [Attainment #14674](https://github.com/the-omega-institute/trureturing/issues/14674) · [Factorization #14688](https://github.com/the-omega-institute/trureturing/issues/14688)

## Gap

Mane v5 credits Ma and Zhang with equality to $h/r$ for positive
remainders and $1+r\le h\le k+r$, and strict inequality relative to $h/r$
at $h=k+r+1$, in the notation $1-n=hk+r$. In particular, at $r=1$ its
§8.5 gives equality for $2\le s\le k+1$ and strict inequality at $s=k+2$.
The $s=1$ case has amplitude zero, while §8.1 lists it in the equality
range. The full upper bound ranges over all $n<0$, including $r=0$.
The strict bound $h/r$ for larger positive remainders is Conjecture 8.8.
[Mane v5, §8.1](https://arxiv.org/html/2507.11596v5#S8.SS1) · [§8.5](https://arxiv.org/html/2507.11596v5#S8.SS5)

## Route

### The upper bound

Put $m=1-n=hk+r$ with $0\le r<k$. Since $|n|=m-1$, the source floor is
$h$ when $r>0$ and $h-1$ when $r=0$. Lean uses
$(\operatorname{Int.natAbs}(n)/k:\mathbb N)$ cast to $\mathbb R$.
The recurrence gives the zero polynomial when $h<r$, the monomial $(-x)^r$
when $h=r$, and the constant one at $(h,r)=(1,0)$. In the remaining cases
the floor is positive, and any root with $x^k=-1$ has amplitude one.

With $B=1+x^k$ the backward sequence has generating function

$$
\sum_{m\ge0}a(k,m)u^m
=\frac{1-x^ku^k}{1-Bu^k+xu^{k+1}}
=1+u^k(1-xu)\sum_{\ell\ge0}(Bu^k-xu^{k+1})^\ell .
$$

Pair the two binomial contributions to the coefficient at $hk+r$.
For $r<h$, $x\ne0$ and $x^k\ne-1$, the resulting root equation is
$f(z)=0$ at $z=-1/x^k$, where

$$
f(z)=z-\frac rh+
\sum_{\substack{1\le i<h\\r+ki\le h-i}}
\frac{\binom{h-i}{r+ki}}{\binom hr}
\frac{z^{ki}\bigl(z-(r+ki)/(h-i)\bigr)}{(1-z)^{ki+i}} .
$$

For $1\le r<h$, let $R=1/h$. On $|z|\le R$ the derivative of the
summand at $i$ is bounded in norm by
$1/(ki-1)!+2/(ki)!+1/(ki+1)!$. The majorants start at most at $7/8$ and
each is at most $1/60$ of the preceding one, so $|f'(z)-1|\le105/118$.
At the real endpoint $R$, the affine term and each summand are nonpositive.
The derivative bound makes $f$ injective on the closed disk, and
$f(\bar z)=\overline{f(z)}$ forces a zero there to be real. Along the real
diameter $f$ is strictly increasing. A zero in the open disk would force
$f(R)>0$, so every reciprocal root satisfies $|z|\ge1/h$.

For $r=0$ and $h\ge2$, write $f(z)=z(1+E(z))$. On the closed disk
$|z|\le1/(h-1)$ the summands of $E$ are bounded in norm by
$1/(ki-1)!+1/(ki)!$. Their majorants start at most at $2/3$ and
each is at most $1/60$ of the preceding one. Thus $|E(z)|\le40/59<1$, and
$1+E(z)$ has no zero there. The reciprocal variable of a nonzero root
is nonzero, so the disk gives $|z|\ge1/(h-1)$ as required.

The identity $|z|=1/|x|^k$ gives the source floor as a pointwise bound for
the amplitudes of the nonzero roots. Taking the supremum gives the stated
inequality. The zero polynomial and an empty amplitude image each contribute
zero.

### The attainment refutation

The recurrence gives

$$
\mathcal F_{-15,3}(x)=-xq(x^3),\qquad
q(t)=t^4+8t^3+18t^2+15t+5=(t+5)(t+1)^3-t.
$$

The intermediate value theorem gives a real root $-A$ with $4<A<5$.
Dividing by $t+A$ leaves a monic cubic with positive coefficients
$b<4$, $c<3$, $d<5/4$. The Cauchy bound places its roots strictly
inside radius $5$. Thus all quartic roots have modulus strictly below $5$.
The nonzero-root amplitude set is finite and nonempty, so its maximum is
strictly below $5$.

At $s=k+2$ the generating function gives the family
$\mathcal F_{-k(k+2),k}(x)=-xQ_k(x^k)$, where

$$
Q_k(t)=(t+k+2)(1+t)^k+(-1)^kt.
$$

For the coefficient of $u^{1+k(k+2)}$, let $j$ count factors
$-xu^{k+1}$ and $\delta\in\{0,1\}$ select the numerator term in $1-xu$.
The equation $k\ell+j+\delta=k(k+1)+1$ with $0\le j\le\ell$ has the
three solutions $(k+1,1,0)$, $(k+1,0,1)$, and $(k,k,1)$ for
$(\ell,j,\delta)$. Their contributions are $-(k+1)xB^k$, $-xB^{k+1}$, and
$(-1)^{k+1}x^{k+1}$, giving the stated identity.

On $|t+1|=2$ one has $|t|\le3$ and
$|(t+k+2)(1+t)^k|\ge(k-1)2^k>3$ for $k\ge3$. By Rouché's theorem,
$Q_k$ has $k$ roots in $|t+1|<2$, counted with multiplicity. Its values
at $-(k+2)$ and $-(k+1)$ are respectively $(-1)^{k+1}(k+2)$ and
$(-1)^k(k^k-(k+1))$. They have opposite signs, placing its remaining
root in $(-(k+2),-(k+1))$. All $k+1$ roots have $|t|<k+2$, and the
real root gives nonzero complex $k$th roots. This proves on paper that
$\zeta_{-k(k+2),k}<k+2$ for every $k\ge3$. At $s=1$ the recurrence
gives $\mathcal F_{-k,k}(x)=-x$, so $\zeta_{-k,k}=0$.

## Falsifier

A nonzero root of a nonzero $\mathcal F_{n,k}$ with
$|x|^k>\lfloor|n|/k\rfloor$ in the source range would refute the bound.
A violated disk estimate in its stated domain or a mismatch in the
reciprocal root equation would invalidate the corresponding proof step.

## Evidence

**Attainment refuted.** The frozen declaration
`D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.result`
has type `¬ claim` and uses the strict bound at $k=3$, $s=5$.
[Lean source](../D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.lean) · [Frozen record](../Golden/Frozen/state/D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.lean.json)

**Upper bound pending canonical Lean verification.** The intended public
statement is
`D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.conjecture_6_6_upper_bound`,
over the carrier `amplitude` and the source range $k\ge3$, $n<0$.
[Blueprint Scribe](../Blueprint/D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.scribe.cs)

## Triage

The theorem concerns the uniform upper-bound inequality. The attainment
refutation settles the universal equality claim. The family at $s=k+2$
and the degenerate case $s=1$ above are paper arguments. The branch-slope
assertions and an exact characterization of attainment for $s>k+2$ remain
outside these results.

## ASSUMED-UNVERIFIED

Publication priority for the uniform upper bound is unverified. The
canonical Lean statement awaits successful compilation.
