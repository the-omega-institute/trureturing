---
slug: dimitrov-2606-12484-conjecture-9
bibkey: dimitrov2026c9
doi: null
url: https://arxiv.org/abs/2606.12484v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Divisors/DimitrovNesbittC9.result
---

# Dimitrov's Conjecture 9

## Problem

S. I. Dimitrov asks whether the following holds for every integer $n\ge 2$
and $k\ge 1$. Set $a=\varphi(n)^k$, $b=\psi(n)^k$, $c=\sigma(n)^k$,
$A=a(b+c)$, $B=b(a+c)$ and $C=c(a+b)$. The inequality is over the reals.
See [arXiv:2606.12484v1, §2, PDF page 5, Conjecture 9](https://arxiv.org/pdf/2606.12484v1#page=5).

$$
\frac{A}{B+C}+\frac{B}{A+C}+\frac{C}{A+B}\ge
\frac{5(n-1)^{2k}+5(n^2-1)^k+2(n+1)^{2k}}
     {(3(n-1)^k+(n+1)^k)((n-1)^k+(n+1)^k)}.
$$

Here $\varphi$ is Euler's totient, $\psi(n)=\prod_{p^e\parallel n}p^{e-1}(p+1)$
is Dedekind's function and $\sigma(n)=\sum_{d\mid n}d$ sums the positive
divisors. Each inner sum uses the powered function values.

## Motivation

The problem extends the case $k=1$ of Theorem 6 to every positive integer
exponent. The exact original statement is `DimitrovNesbittC9.claim`. The Lean
binders range over natural numbers subject to the original lower bounds,
and the function values and $n$ are cast to the reals before the indicated
arithmetic. See the [source note](../Library/ArithUnits/dimitrov2026c9.md).

## Gap

The source states the full power inequality as a conjecture. The literature
screen in [#36089](https://github.com/the-omega-institute/trureturing/issues/36089)
found the general analytic inequality in the pinned Mazur supplier and
different power-quotient statements in Dimitrov–Lazarova Part 4, DOI
`10.3390/math14213935`. The screen found no settlement of the full
Conjecture 9 in those sources.

## Route

Put $u=(n-1)^k$ and $v=(n+1)^k$. Totient positivity and its upper bound
give $0<a\le u$. The arithmetic bounds `psi_ge` and `sigma_ge_psi` give
$u\le v\le b\le c$. Apply `DimitrovLowerBoundsC4C5.mixed_bound` at exponent
one to $a,b,c$ and use $v/u\le b/a$. This gives
$0<A\le B\le C$ and $1\le r\le B/A\le C/A$ for $r=(u+v)/(2u)$.
The [Mazur supplier](../Library/ArithUnits/mazur2026nesbitt.md),
available as `DimitrovNesbittC8.normalized_nesbitt_ratio_inequality`, bounds
the sum of the three fractions below by $(4r^2+r+1)/(2(r^2+r))$.
Substituting $r$ and using $uv=(n^2-1)^k$ yields the source fraction.

## Falsifier

An exact pair $(n,k)$ with $n\ge 2$ and $k\ge 1$ at which the real
left-hand side is strictly smaller than the displayed bound would
refute the claim.

## Evidence

[DimitrovNesbittC9.result](../Blueprint/D5/S3/Arith/Divisors/DimitrovNesbittC9.md)
proves the entire `claim` in
[DimitrovNesbittC9.lean](../D5/S3/Arith/Divisors/DimitrovNesbittC9.lean).
The presentation and resolution entry come from the
[typed Scribe](../Blueprint/D5/S3/Arith/Divisors/DimitrovNesbittC9.scribe.cs).
The [Reg mirror](../Reg/D5/S3/Arith/Divisors/DimitrovNesbittC9.lean)
represents the same two bounded parameters and the real inequality.

## Triage

**Proved in Lean.** `DimitrovNesbittC9.result` proves the full inequality,
including all three powered inner sums. The common ratio bound makes the
analytic theorem applicable to both normalized terms.

**Proved by substitution.** Every prime $n$ attains equality for every
$k\ge 1$. The prime formulas give $a=u$ and $b=c=v$, hence
$A=2uv$ and $B=C=v(u+v)$. Both normalized ratios then equal $r$.
Substituting $B/A=C/A=r$ into the three fractions gives
$1/(2r)+2r/(1+r)=(4r^2+r+1)/(2(r^2+r))$. Thus the displayed
bound is attained within the arithmetic domain for each exponent.

**Open in this dossier.** The equality classification over composite $n$
and applications to the distinct Part 4 inequalities are outside the
settlement recorded here. The source presents the conjecture after
Theorem 6 and does not use it as a hypothesis in a later proof.

## ASSUMED-UNVERIFIED

The search recorded in #36089, the arXiv version history, the pinned
public donor tree and the targeted literature search have bounded
coverage. Publication priority remains unverified.
