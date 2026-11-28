---
slug: kaygorodov-martin-gonzalez-viruel-2026-char-two-odd-extensions
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction
---

# Perfect evolution algebras from odd-degree extensions in characteristic two

## Problem

Let $K$ be a field of characteristic two and $L/K$ an extension of finite
odd degree $d>1$. On $V=\ker(\operatorname{Tr}_{L/K})$, construct a perfect
evolution product $\mu$ with $\dim_K V=d-1>0$. Require that $\mu(x,x)$ agrees
with $x^2$ in $L$ and that $\mu(x,x)=a x$ holds exactly when $x=0$, for
every $a\in K$ and $x\in V$. Taking $a=1$ gives zero as the only idempotent.
This is a characteristic-two family within Conjecture 1 of Kaygorodov,
Martín González and Viruel.
[Conjecture 1](https://arxiv.org/html/2610.22248v1#Thmconjecture1)

## Motivation

A perfect evolution algebra has a commutative bilinear product whose pair
products span the algebra and a natural basis whose mixed products vanish.
The trace kernel provides a carrier with a square map inherited from the
field and excludes every nonzero base-field scalar.

## Gap

Theorem 18(2) of the survey gives a two-dimensional perfect evolution algebra
without nonzero idempotents when a cubic extension exists. Lyubich and
Tsukerman construct a commutative quotient algebra from an odd-degree
extension and rule out nonzero scalar eigenvectors of its square map.
The characteristic-two trace projection identifies that quotient's square
map on trace-zero representatives. The evolution construction defines
its own product using zero mixed basis products and proves that the basis
squares span.
[Survey, Theorem 18(2)](https://arxiv.org/html/2610.22248v1#Thmtheorem18) ·
[Lyubich–Tsukerman, §3, equations (3.1)–(3.2)](https://arxiv.org/html/1403.4623v1#S3.2)

## Route

The inseparable degree is a power of two dividing the odd degree $d$, so
the extension is separable. The trace takes $1$ to $1$, and trace commutes
with squaring in characteristic two. Thus $V$ has dimension $d-1$ and is
closed under field squaring. Choose a basis $b$ of $V$, set
$\mu(b_i,b_i)=b_i^2$, and set $\mu(b_i,b_j)=0$ for $i\ne j$. Extend
bilinearly. The Frobenius identity makes $\mu(x,x)=x^2$ in $L$. The
Frobenius images of a linearly independent family in a separable extension
are linearly independent over $K$, so the $d-1$ basis squares span $V$.
If $x^2=a x$ with $x\ne0$, cancellation gives $x=a$ in $L$. Taking traces
then gives $a=0$, a contradiction.

## Falsifier

A characteristic-two field with a finite odd-degree extension $L/K$ of
degree $d>1$ for which the trace kernel has the wrong dimension or admits
no product satisfying the stated conditions would refute the family.
The claim includes imperfect base fields and degrees beyond three.

## Evidence

`CharTwoOddExtension.exists_perfect_evolution_algebra` verifies the trace
kernel dimension and positivity, constructs the bilinear product, proves
the natural-basis and span properties, and establishes both square laws.
The explicit diagonal construction, including the span of its squares, is
the new mathematical step.
[Lean theorem](../D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension.lean) ·
[Statement and proof outline](../Blueprint/D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension.md)

## Triage

Theorem-level characteristic-two family. The cases of Conjecture 1 in
other characteristics beyond the established results remain open.

## ASSUMED-UNVERIFIED

Priority beyond the cited cubic case and quotient construction is unverified.
