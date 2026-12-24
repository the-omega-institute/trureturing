---
slug: calderini-odd-degree-differential-spectrum
bibkey: calderini2026quinticinverse
doi: 10.48550/arXiv.2612.04615
url: https://arxiv.org/abs/2612.04615v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result
---

# Calderini's odd-degree differential spectrum

## Problem

For every odd natural $m\ge 3$ and every field $F$ of size $q=2^m$, set
$f(x)=x^{-1}+x^5$ with $0^{-1}=0$. Let $\omega_k$ count the ordered pairs
$(a,b)\in F^\times\times F$ with exactly $k$ solutions of
$f(x+a)+f(x)=b$. The conjectured spectrum is
$$
\omega_2=2^{2m-2},\qquad
\omega_4=2^{m-2}(2^{m-1}-1),\qquad
\omega_0=(q-1)q-\omega_2-\omega_4,
$$
with $\omega_k=0$ for every other $k$.
[Remark 8.10](https://arxiv.org/html/2612.04615v1#S8.Thmtheorem10) and
[question (5)](https://arxiv.org/html/2612.04615v1#S10.I1.i5) give the source.

## Motivation

Theorem 8.7 of the preprint bounds the fiber sizes. The conjecture specifies
the number of pairs attaining each size.

## Gap

The pinned preprint poses the exact multiplicities as a conjecture after
reporting finite computations for $m=3,5,7,9$. The bounded literature and
repository searches in [issue #42125](https://github.com/the-omega-institute/trureturing/issues/42125)
found no prior resolution of the exact statement in their checked scope.

## Route

Normalize $a,b$ to $c=a^{-6}$ and $d=a^{-5}b+1$. With $y=x/a$, each
nonzero trace-zero root $s=y^2+y$ of $s^3+s^2+ds+c=0$ accounts for two
inputs. The two inputs with $s=0$ contribute if $d=c$. Four-element
fibers correspond to a nonzero trace-zero element when $d=c$, or to a
two-element subset of the nonzero trace-zero elements when $d\ne c$.
Counting these fibers, all input incidences, and all difference pairs
gives the exact spectrum.

## Falsifier

A field and allowed $m$ with a different multiplicity would disprove the
corresponding formula.

## Evidence

The theorem is `D5.S3.Arith.FiniteFields.CalderiniOddSpectrum.result`.
It derives characteristic two from the field cardinality and uses
`fourFiberEquiv` to count the four-element fibers.

## Triage

The spectrum statement covers the full quantifier range in Remark 8.10.
The bijection constructs one four-element fiber for each nonzero trace-zero
element and one for each unordered pair of distinct such elements. There are
$h=2^{m-1}-1$ nonzero trace-zero elements, so $\omega_4=h+\binom{h}{2}>0$
for every odd $m\ge 3$. Thus differential uniformity is exactly $4$ in this
range.

The question about nonlinearity is a separate part of question (5).

## ASSUMED-UNVERIFIED

The literature finding is limited to the sources searched in
[issue #42125](https://github.com/the-omega-institute/trureturing/issues/42125).
Worldwide priority and exhaustive literature coverage remain unverified.
