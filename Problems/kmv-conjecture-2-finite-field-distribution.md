---
slug: kmv-conjecture-2-finite-field-distribution
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation
---

# Finite-field idempotent counts along powers of two

## Problem

Ivan Kaygorodov, Cándido Martín González and Antonio Viruel, *Evolution
algebras: a survey of results and a list of open problems*, arXiv:2610.22248v1,
§2.3, Conjecture 2, printed p. 27, give the following clause before the
semicolon.

> Consequently, by Chebotarev’s theorem, for fixed $n$ and $q → ∞$ the number of non-zero idempotents of a random perfect evolution $\mathbf F_q$-algebra is distributed like the number of fixed points of a random permutation of $2^n-1$ letters

Remark 23, printed p. 19, specifies uniform sampling from all invertible
structure matrices over the given field. For every positive dimension $n$,
nonnegative integer count $k$ and real tolerance $\varepsilon>0$, the
distribution clause asks for a threshold $Q$ such that the two masses at
$k$ differ by less than $\varepsilon$ for every prime $p$ and positive
integer $r$ with $q=p^r\ge Q$. The first mass counts nonzero solutions of
$A x^{[2]}=x$ for uniform $A\in\mathrm{GL}_n(\mathbf F_q)$, where $x^{[2]}$
squares each coordinate. The second mass counts fixed letters for a
uniform permutation of $2^n-1$ letters.
[Original PDF](https://arxiv.org/pdf/2610.22248v1#page=27) · [Preregistration #35744](https://github.com/the-omega-institute/trureturing/issues/35744)

## Motivation

The printed limit permits the characteristic to stay equal to two as the
field order grows. That family permits a direct test of the proposed law
at a single fixed dimension and count.

## Gap

Liu’s Theorem 1.6(c) already proves that the characteristic-two idempotents in
the same model form a vector space over the two-element field, so the total
count including zero is a power of two. Its proof appears on printed p. 9.
The Poisson law of Theorem 1.6(b) concerns fixed odd field order and growing
dimension. The consequence here compares the characteristic-two support
with the permutation law at fixed dimension.
[Liu’s preprint](https://doi.org/10.5281/zenodo.23607776)

## Route

In a fixed natural basis the columns of $A$ are the basis squares and span
the product space. Invertibility is therefore equivalent to perfectness.
Both masses divide the cardinality of the event by the cardinality of the
sample space. In characteristic two the square map is additive, so the sum
of any two distinct nonzero idempotents is a third distinct nonzero
idempotent.

## Falsifier

At dimension three the matrix law assigns mass zero to count two over
every field of order $2^r$ for $r\ge1$. A five-cycle in the symmetric group
on seven letters fixes the other two letters, so the permutation law
assigns positive mass $c$ to that count. For each threshold $Q$, the field
of order $2^{Q+1}$ exceeds it and the difference $c$ violates the
tolerance $c/2$.

## Evidence

`D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.result`
proves the literal negation of the closed affirmative `claim`. The proof
uses the canonical finite-field family and its cardinality theorem. The
Scribe result associates this dossier with the designated theorem using
`ResolutionKind.Refuted`.

## Triage

### What the settlement shows

- The designated Lean result refutes the fixed-dimension distribution for
  uniform invertible structure matrices over all sufficiently large prime
  powers. The mass gap persists along the entire characteristic-two family.
- Remark 23 proves that the mean nonzero idempotent count is one for every
  finite field under this sampling. That mean is compatible with the
  characteristic-two support restriction. The experiments over odd prime
  fields in the survey address a different family.
- The generic Galois assertion over $\mathbb Q$, prime-only and
  odd-characteristic limits, and the separately printed zero-count
  expression fall outside this settlement.

## ASSUMED-UNVERIFIED

The bounded literature screen in the preregistration found Liu’s support
theorem and no statement of this exact fixed-dimension consequence.
Uninspected literature and the sources unavailable in that screen remain
unverified. Priority is unclaimed.
