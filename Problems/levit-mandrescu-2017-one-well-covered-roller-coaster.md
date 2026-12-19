---
slug: levit-mandrescu-2017-one-well-covered-roller-coaster
bibkey: levitmandrescu2017rollercoaster
doi: 10.1007/s00373-017-1834-z
url: https://arxiv.org/abs/1612.03736v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/WellCoveredPowerCliqueProduct.WellCovered
---

# Levit–Mandrescu Conjecture 3.1

## Problem

For each positive independence number $q$ and every permutation $\sigma$
of $J_q=\{\lceil 2q/3\rceil,\ldots,q\}$, construct a finite 1-well-covered
graph $G$ of independence number $q$ with
$s_{\sigma(i)}(G)<s_{\sigma(j)}(G)$ for all $i<j$ in $J_q$. Here $s_r(G)$
counts independent sets of size $r$. The order of $G$ is existential.
[Conjecture 3.1](https://arxiv.org/pdf/1612.03736v1#page=7)

## Motivation

The size of the independence number bounds the degrees of the independence
polynomial. The question asks how much freedom remains in its upper
coefficients when every one-vertex deletion must preserve well-coveredness.
[Definition of 1-well-covered](https://arxiv.org/pdf/1612.03736v1#page=2)

## Gap

The construction dilates a joined well-covered graph so that maximal
independent-set size is preserved after deletion. The dilation multiplies each coefficient
of degree $i$ by $2^i$, so the construction must allocate its copy counts
against the dilated coefficients.

## Route

Complement the Cutler–Pebody compatibility blocks, join natural numbers
of copies, and replace each vertex by a two-vertex clique. Rational weights
are differences of successive targets divided by $2^i\binom qi$. The exact
table count bounds the difference between each normalized coefficient and
its target by less than one quarter. [Compatibility construction](https://arxiv.org/pdf/1412.4595v1#page=3)

## Falsifier

A counterexample to the claimed construction would be a positive $q$ and a
tail permutation for which a specified pair is tied or reversed, or a
maximal independent set of the constructed graph or one of its deletions
with size different from $q$.

## Evidence

`D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster.result`
constructs the finite graph and proves both the deletion property and the
strict coefficient inequalities.

## Triage

The construction gives order at least two, keeps independence number $q$
after every deletion, and gives each vertex a neighbor in its own fiber.
It covers $q=1$ and every other singleton tail, where the strict comparisons
quantify over an empty set of pairs.

## ASSUMED-UNVERIFIED

The literature scope in [the problem's source record](https://github.com/the-omega-institute/trureturing/issues/45707)
provides the boundary of the priority search. Priority beyond its indexed
and inspected literature remains unverified.
