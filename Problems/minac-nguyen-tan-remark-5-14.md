---
slug: minac-nguyen-tan-remark-5-14
bibkey: minacnguyentan2026isomorphic
doi: 10.1017/S1446788726101712
url: https://arxiv.org/abs/2411.01768v2
triage: theorem
motivation_gids:
  - D5/S3/ArithUnits/PrimeAdditiveGenerator
---

# Fixed-modulus gcd-graphs with unequal factor degrees

## Problem

Fix a nonzero nonunit polynomial over a finite field. Suppose any two
distinct monic irreducible divisors have different degrees. Must any two
distinct sets of monic divisors excluding the modulus give nonisomorphic
gcd-graphs? The graphs have the same polynomial quotient as vertex set.
The gcd of the difference of any pair of representatives with the
modulus, taken monic, determines adjacency by membership in the divisor
set.
[Definition 1.1, pp. 2–3](https://arxiv.org/pdf/2411.01768v2#page=2) ·
[Vertex and adjacency clauses, p. 3](https://arxiv.org/pdf/2411.01768v2#page=3) ·
[Remark 5.14](https://arxiv.org/pdf/2411.01768v2#page=21) ·
[Journal](https://doi.org/10.1017/S1446788726101712) ·
[Issue #45159](https://github.com/the-omega-institute/trureturing/issues/45159)

## Motivation

The frozen additive generator theorem for prime residue fields says that
each nonzero element of `ZMod p` generates its additive group. The witness
starts over the prime field `ZMod 2` and uses its three-entry coefficient
vectors to describe the additive coordinates of each cubic quotient.
[Additive generators modulo a prime](../Blueprint/D5/S3/ArithUnits/PrimeAdditiveGenerator.md)

Different irreducible degrees distinguish the sizes of the corresponding
prime quotients. Products of factors can still have the same total degree.
Here the product of the degree-one and degree-two factors gives a quotient
of the same size as the quotient by the degree-three factor.

## Gap

The distinct-degree hypothesis omits equalities between sums of factor
degrees. A graph defined by inequality in one quotient coordinate can
exchange that coordinate with another of the same cardinality.

## Route

Over the binary field set $A=X$, $B=X^2+X+1$, $C=X^3+X+1$ and $f=ABC$.
Use $D_1=\{1,A,B,AB\}$ and $D_2=\{1,A,B,C,AC,BC\}$. The polynomials
$B$ and $C$ are rootless and have degree two and three, respectively.
The prime divisor property accounts for all irreducible divisors of $f$.
For every divisor of $f$, membership in $D_1$ is equivalent to failure
of divisibility by $C$, and membership in $D_2$ is equivalent to failure
of divisibility by $AB$. Applying these equivalences to the gcd gives
inequality of the corresponding quotient coordinates.

## Falsifier

The sets are distinct because only $D_2$ contains $C$. Both consist of
proper monic divisors. Chinese remaindering identifies the common vertex
set with the product of the quotients modulo $AB$ and $C$. Each quotient
has eight elements represented by polynomials of degree below three.
Swapping the two remainder coefficient vectors carries adjacency for
$D_1$ to adjacency for $D_2$.

## Evidence

The Lean result has type `¬ claim`. The claim quantifies over arbitrary
finite fields and monic nonunit moduli, with one modulus shared by the
graphs. The proof uses the principal ideal quotient, the normalized
polynomial gcd and a `SimpleGraph.Iso`. For every pair of polynomial
representatives the graph adjacency is equivalent to the printed gcd
test. The irreducible-factor hypothesis is checked for every pair of
distinct monic irreducible divisors of the witness modulus.
[Lean source](../D5/S3/ArithUnits/MinacNguyenTanRemark514.lean)

## Triage

Theorem-level refutation of Remark 5.14. The witness has pairwise distinct
irreducible degrees $1$, $2$ and $3$. Since $1+2=3$, the grouped modulus
$AB$ and the irreducible modulus $C$ both have degree three. Their eight-element
quotient coordinates can be exchanged to give the required graph isomorphism.

## ASSUMED-UNVERIFIED

The bounded source screen covered arXiv v2 and the journal version, the
OpenAlex citing records, the accessible text of *On gcd-graphs over finite
commutative rings*, and the repository issue search recorded in #45159.
Both versions retain the question. No explicit resolution surfaced in the
screened text. Publication priority beyond this scope remains unverified.
[Version history](https://arxiv.org/abs/2411.01768) ·
[Indexed citations](https://openalex.org/W4404352910) ·
[Related finite-ring paper](https://arxiv.org/abs/2503.04086) ·
[Issue #45159](https://github.com/the-omega-institute/trureturing/issues/45159)
