---
slug: viren-2026-p8-explicit-sampling-density
bibkey: viren2026uniformaveragemixing
doi: 10.48550/arXiv.2612.12347
url: https://arxiv.org/html/2612.12347v1#S7.p3.1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Walks/VirenP8/Support.result
---

# An explicit sampling density for uniform average mixing on the eight-vertex path

## Problem

Shourya Viren asks, “Third, is there a natural explicit sampling density on
$P_8$?” Uniform average mixing requires one probability law for all entries of
the mixing matrix of the eight-vertex path. [arXiv:2612.12347v1, Section 7, third question](https://arxiv.org/html/2612.12347v1#S7.p3.1)

## Motivation

The path adjacency $A$ has entry one for consecutive vertices and zero
otherwise. At time $t$ its physical mixing matrix has entries
$|(exp(itA))_{uv}|^2$. Proposition 3.7 establishes existence of smooth
positive-time densities with uniform average mixing. A formula gives a
specific law with a fixed window width. The finite-support theorem
`D5/S3/Quantum/Walks/VirenP8/Support.result` establishes a separate sampling law
on at most sixteen times. [Viren, Proposition 3.7](https://arxiv.org/html/2612.12347v1#S3.Thmtheorem7)

## Gap

The versioned source leaves the explicit density question open after the
existence result of Proposition 3.7. [Viren, Section 7](https://arxiv.org/html/2612.12347v1#S7.p3.1) · [Issue #42595](https://github.com/the-omega-institute/trureturing/issues/42595)

## Route

Set $a=2\cos(2\pi/9)$, $b=2\cos(4\pi/9)$, and $\eta=1/1024$. Define
$$
P(x,y,z)=
\left(1-\frac{\cos(2x+y)+\cos(x+2y)+\cos(x-y)}{4}\right)
\left(1-\frac{\cos(x+y-z)+\cos(x+z)+\cos(y+z)}{3}\right).
$$
Then $f(t)=2(\eta/\pi)\operatorname{sinc}^2(\eta t)P(at,bt,t)$ for $t>0$,
where $\operatorname{sinc}(0)=1$ and $\operatorname{sinc}(x)=\sin(x)/x$ otherwise.

1. Expand the product as a sum over two seven-term sets of lattice characters.
   After a shift by an eigenvalue difference the coefficient of the zero lattice index is
   $1$ on the diagonal, $-1/8$ for distinct modes of the same parity, and $0$
   for modes of opposite parity.
2. Bound the two algebraic frequencies using $a^3-3a+1=0$ and $b=a^2-2$.
   The integer residue bound and the rational approximation errors put every
   nonzero shifted frequency outside the triangular Fourier window of width
   $2\eta$. The evenness of the cosine integrands reduces the full real line
   calculation to the positive half-line.
3. Expand each physical mixing entry in the Dirichlet sine projectors.
   The ordinary and reversal-signed completeness identities and the diagonal
   sum of squares give $1/8$ from the target cosine moments.

## Falsifier

The formula must be nonnegative and smooth on $(0,\infty)$, be
Lebesgue-integrable there, and have integral one. The same formula must satisfy
$\int_0^\infty f(t)| (\exp(itA))_{uv}|^2\,dt=1/8$ for every ordered vertex pair.
A failed cosine moment at one of the 64 ordered mode pairs would refute the
coefficient calculation used by the construction.

## Evidence

`D5/S3/Quantum/Walks/VirenP8/ExplicitDensity.result` proves the displayed
formula and the probability density conditions. It also proves all 64 ordered
cosine moments for $\lambda_r=2\cos((r+1)\pi/9)$ and the entrywise integral
equality for the merged physical adjacency.

## Triage

Proved for $P_8$. The separated lattice frequencies permit exact coefficient
extraction by a single explicitly scaled Fourier window. The question about
the minimum cardinality of a finite time support remains open.
[Viren, Section 7](https://arxiv.org/html/2612.12347v1#S7.p3.1)

## ASSUMED-UNVERIFIED

Forward-citation coverage is incomplete. [Issue #42595](https://github.com/the-omega-institute/trureturing/issues/42595)
