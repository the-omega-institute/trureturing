---
slug: costoya-fernandez-ouaridi-viruel-2026-ternary-envelope-odd-field
bibkey: costoya2026commutative
doi: 10.48550/arXiv.2609.32784
url: https://arxiv.org/abs/2609.32784v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction
---

# Ternary evolution envelopes over fields with two nonzero and at least four elements

## Problem

Let $K$ be a field with $2\ne 0$ and $4\le |K|$. Does every commutative
bilinear product on a three-dimensional $K$-vector space admit an evolution
envelope of dimension at most five? An envelope is an injective multiplicative
linear map into an algebra with a natural basis, meaning distinct basis vectors
have zero product, and the span of all target products lies in the image.
This gives nonattainment of $3(3+1)/2=6$ in the specified field range of
Question 3.7. [Definition 3.1 and Question 3.7](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem7) ·
[Survey Question 42](https://arxiv.org/html/2610.22248v1#Thmquestion42)

## Motivation

Theorem 3.5 gives the triangular upper bound over any field. In dimension
three, saving a coordinate requires a five-term decomposition that also
separates all source vectors, including when the product is degenerate.
[Source theorem](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem5)

## Gap

Dylan Z. Liu's Theorem 1.2 and §5.2 already give $\operatorname{edim}(A)<6$
for every ternary commutative algebra over a field of characteristic different
from two other than $\mathbb F_3$. This is exactly the field range $2\ne0$
and $4\le |K|$, including finite and infinite fields. Liu uses a pencil in
the multiplication kernel to find a quadratic form with a nonsingular
rational zero. His proof of Proposition 3.3 uses a polynomial identity to
show that the rational zeros determine the form up to scalar. The Lean
derivation below uses the same quadratic-form strategy with a polar
determinant and a hyperbolic pair.
[Liu, Theorems 1.2 and 2.4, Proposition 3.3 and §5.2](https://doi.org/10.5281/zenodo.23608107)

## Route

Take the multiplication map on the six basis-pair slots. Its kernel has
dimension at least three. A polar determinant for two independent forms in
the kernel gives a kernel quadric with a smooth isotropic covector. Split off a
hyperbolic pair. Three nonzero field scalars suffice to show that any quadric
vanishing at every isotropic covector is proportional to the chosen kernel
quadric. The corresponding rank-one profiles span its five-dimensional
annihilator. Five basis profiles decode the multiplication rows, and the five
selected covectors separate the source vectors. This gives the embedding into
the coordinate evolution algebra with every basis square in the image.

## Falsifier

A ternary commutative bilinear product over a field in the stated range
whose every evolution envelope has dimension at least six would falsify the
bound. The specified construction is also falsified by a failure of the
coordinate natural basis, injectivity, multiplicativity or whole product-span
containment.

## Evidence

The Lean statement constructs a target of finite rank exactly five, verifies
its coordinate basis is natural, and proves all the envelope conditions for
every source product satisfying the hypotheses.
[Lean source](../D5/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope.lean) ·
[Statement and proof outline](../Blueprint/D5/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope.md)

Over the excluded field $\mathbb F_3$, multiplication in $\mathbb F_{27}$
attains six. In an evolution target of dimension $m$, each natural-basis
coordinate contributes one term in a bilinear multiplication algorithm.
Taking a linear left inverse of the embedding sends each target basis square
back to a source output vector and proves the source bilinear rank is at most
$m$. The Winograd and de Groote bound makes the bilinear rank at least
$2n-1$, with equality only when $n\le q/2+1$. At $(q,n)=(3,3)$ the equality
condition fails, so the rank is at least six. The general evolution-envelope
construction gives the matching upper bound. Liu's Theorem 1.3(b) also
gives attainment for this example.
[Ballet, Pieltant, Rambaud and Sijsling, Section 1.2](https://arxiv.org/pdf/1601.00126v2#page=2) ·
[CFV Theorem 3.5](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem5) ·
[Liu, Theorem 1.3(b)](https://doi.org/10.5281/zenodo.23608107)

## Triage

Formalized nonattainment of six in dimension three under the stated field
hypotheses, with a target of dimension exactly five.

## ASSUMED-UNVERIFIED

Publication priority for the polar-determinant and hyperbolic-pair derivation
remains unverified.
