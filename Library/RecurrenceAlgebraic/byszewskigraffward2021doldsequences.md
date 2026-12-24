---
bibkey: byszewskigraffward2021doldsequences
authors: Jakub Byszewski, Grzegorz Graff, and Thomas Ward
year: 2021
title: Dold sequences, periodic points, and dynamics
doi: 10.1112/blms.12531
url: https://arxiv.org/abs/2007.04031v4
claim: "Lemma 2.8, credited to Babenko and Bogatyĭ, characterizes bounded Dold sequences as periodic, with a finite integral elementary periodic expansion."
strata_touched:
  - D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks
license: citation-only
triage: anchor
---

# Bounded Dold sequences and finite periodic expansions

## Verified locator

https://doi.org/10.1112/blms.12531

https://arxiv.org/abs/2007.04031v4

Lemma 2.8 says that a Dold sequence is bounded if and only if it is periodic.
In this case it is a finite integral linear combination of the elementary
periodic sequences $\operatorname{reg}_j(n)=j\mathbf{1}_{j\mid n}$.
The bounded-to-finite-support argument applies Möbius inversion to the
integer coefficients of the expansion. It bounds the absolute value of the
coefficient at $n$ by a bound for the sequence times the divisor count
divided by $n$, then uses integrality. The paper credits I. K. Babenko and
S. A. Bogatyĭ [10].
[Lemma 2.8, pp. 8–9](https://arxiv.org/pdf/2007.04031v4#page=8) · [Babenko–Bogatyĭ](https://doi.org/10.1070/IM1992v038n01ABEH002185)

For $a_n=\sum_{j\mid n}j e_j$ with integral $e_j$, the elementary periodic
coefficients are exactly $e_j$. In the numerical semigroup application
$|a_n|\le d$ follows from the inverse-root power sums once all inverse roots
have modulus at most one. Pairing divisors gives $\tau(n)\le2\sqrt n$ and
the explicit sufficient cutoff $n>4d^2$. The degree-length late-block
hypothesis is used in the preceding Vandermonde argument. Literature
priority for that precise criterion remains open.
