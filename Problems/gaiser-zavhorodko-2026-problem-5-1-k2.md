---
slug: gaiser-zavhorodko-2026-problem-5-1-k2
bibkey: gaiserzavhorodko2026unitfractions
doi: 10.48550/arXiv.2612.02949
url: https://arxiv.org/html/2612.02949v1#S5.Thmtheorem1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2.result
---

# Gaiser–Zavhorodko Open Problem 5.1 for k = 2

## Problem

Collier Gaiser and Mykyta Zavhorodko, arXiv:2612.02949v1, Open Problem 5.1:

> Let $k\in\mathbb{N}\backslash\{1\}$. Is it true that $f(\mathcal{L}_{k},\mathcal{U}_{\ell})\leq(k+1)\ell$ for all sufficiently large $\ell$?

The quantifiers are $\forall k\ge2\ \exists\ell_0(k)\ \forall\ell\ge\ell_0(k)$. This dossier concerns $k=2$, with cutoff 98. At every $\ell\ge98$, a red and blue colouring of $[1,3\ell]$ has a red solution of $a+b=c$ or a blue solution of $\sum_{i=1}^{\ell}1/u_i=1/v$. Every entry, including $c$ or $v$, belongs to the interval. Repeated entries are allowed. [Primary text](https://arxiv.org/html/2612.02949v1#S5.Thmtheorem1)

## Motivation

The eventual bound $3\ell$ improves the previous upper bound $4\ell$ in Corollary 4.3. The restriction to sufficiently large lengths matters since Table 4 gives $f(\mathcal L_2,\mathcal U_5)=20$. [Corollary 4.3 and Table 4](https://arxiv.org/html/2612.02949v1#S4.Thmtheorem3)

## Gap

The literature screen found no published resolution of this branch. The argument is a formalization of the supplied hand proof. [Preregistration and proof provenance](https://github.com/the-omega-institute/trureturing/issues/39775)

## Route

In a colouring avoiding both solutions, a blue $v$ forces $v\ell$ red whenever it lies in the interval. Sums and positive differences of red numbers are blue whenever they lie in the interval.

When 1 is blue, $\ell$ is red and $2\ell$ is blue, so 2 is red. For even $\ell$, use the two denominators $\ell\pm2$ in equal half-sums with respective multiplicities $(\ell\pm2)/2$. For odd $\ell$ with 3 red, use $\ell\pm3$ instead. If $\ell$ is odd and 3 is blue, the blocks with multiplicities $2,\ell-2$ on $3,3(\ell-2)$ and $3,\ell-3$ on $6,2(\ell-3)$ force the red triple $\ell+2(\ell-3)=3(\ell-2)$.

When 1 is red, 2 is blue. A blue $6s$ with $0<s<\ell$ forces $3(\ell-s)$ red using multiplicities $s,\ell-s$. If $3d$ is red, $d\le s$, $s+d<\ell$, $2s\le\ell$, and $\ell-s\equiv d\pmod{2}$, the red sum and difference rule supplies blue denominators $3(\ell-s)\pm3d$. The two associated multiples of $1/6$ and the block $s/(6s)$ would give the forbidden sum $1/2$. Thus $6s$ is red. For even $\ell$, $s=d$ forces a red double whenever $2d<\ell$. For odd $\ell$, use $s=d+1$ and $s'=3d/2+1$ for positive $d$ divisible by 4 with $3d\le\ell-2$. This forces the red triple $6s+3d=6s'$. Both parities therefore force all positive multiples of 12 through $\ell-2$ blue.

Choose the largest multiple of 16 coprime to 3 in $[3\ell-33,3\ell-2]$. It is $y=3(\ell-t)\pm1$ with $1\le t\le11$. The parity bounds give blue $6t$, then red $3(\ell-t)$ and blue $y$. The blue denominators 48 and 96 give a block of length $s$ in $\{4,5,6\}$ with sum $1/16$. Choose $s$ so that $x=8(\ell-s-5y/16)$ is divisible by 24. The window gives $\ell/2-43\le x\le\ell/2+101/2$. The upper bound implies $x\le\ell-2$ for $\ell\ge105$. For $98\le\ell\le104$, divisibility gives $x\le96\le\ell-2$. The block of length $s$, followed by $x/8$ copies of $1/x$ and $5y/16$ copies of $1/y$, has length $\ell$ and sum $1/2$.

## Falsifier

An avoiding colouring of $[1,3\ell]$ at an integer $\ell\ge98$ would falsify the stated uniform cutoff.

## Evidence

The Lean declaration `D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoK2.result` represents the blue inputs as a list of length $\ell$ and checks their sum in $\mathbb Q$. Its Boolean colouring function is used only on the stated interval. Since $3\ell$ has the forcing property, the least forcing endpoint is at most $3\ell$.

## ASSUMED-UNVERIFIED

The $k=2$ proof uses no unverified mathematical premise. The least sufficient cutoff and the eventual bound for $k\ge3$ are outside its scope.

## Triage

- Proved in Lean: the uniform $3\ell$ bound for the $k=2$ branch at every $\ell\ge98$.
- Open here: the least sufficient cutoff for $k=2$ and the eventual assertion for fixed $k\ge3$.
