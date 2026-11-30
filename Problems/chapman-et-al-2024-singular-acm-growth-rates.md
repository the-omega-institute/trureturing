---
slug: chapman-et-al-2024-singular-acm-growth-rates
bibkey: chapman2024plengths
doi: 10.48550/arXiv.2411.17010
url: https://arxiv.org/abs/2411.17010v1
triage: theorem
motivation_gids:
  - D5/S3/Factorization/ExponentCoordinates/PrimeExponentBijection
---

# Three factorization length growth rates in singular arithmetical congruence monoids

## Problem

Spencer Chapman, Eli B. Dugan, Shadi Gaskari, Emi Lycan, Sarah Mendoza De La Cruz,
Christopher O’Neill, and Vadim Ponomarenko ask in Question 3.8 of *Some asymptotic
results on p-lengths of factorizations for numerical semigroups and arithmetical
congruence monoids*, “Given a singular ACM \(M_{a,b}\) and \(x\in M_{a,b}\) with
\(x>1\), determine the asymptotic behavior of \(\ell_0^M(x^n)\), \(\ell_1^m(x^n)\),
and \(\ell_\infty^m(x^n)\) as functions of \(n\).” The question is on printed
p. 11 of arXiv v1. Section 3 specifies growth rates. [Preprint](https://arxiv.org/pdf/2411.17010v1#page=11)
· [Journal listing, 50(3), 509–523](https://www.math.uh.edu/~hjm/Vol50-3.html)
· [Issue #36856](https://github.com/the-omega-institute/trureturing/issues/36856)

Fix positive integers \(a,b\) with \(a^2\equiv a\pmod b\) and
\(d=\gcd(a,b)>1\). The monoid contains 1 and precisely the integers
\(y>1\) with \(y\equiv a\pmod b\). An atom is a nonunit with no product
decomposition into two nonunits. For a fixed \(x>1\) in the monoid, every
factorization of \(x^n\) is a finite multiset of its atoms with product \(x^n\).
Write \(L_0(n)\) for the maximum number of distinct entries, \(m_1(n)\) for
the minimum multiset cardinality, and \(m_\infty(n)\) for the minimum of
the largest multiplicity, each extremized over the entire factorization set.

## Motivation

Prime exponent coordinates identify the loss of one free coordinate in
every singular ACM atom. The relevant rank is the number of distinct primes
of the fixed element. Atomic factorizations of a single power impose a
shared sum constraint on each coordinate.

## Gap

Theorem 3.5 of Chapman et al. gives the linear minima for a family in
\(M_{4,6}\). Propositions 3.6–3.7 give the support exponents for \(x=28,40,70\).
Banister et al.'s Theorem 2.4(1) already implies the local ordinary-length
rate. Baginski, Chapman, and Schaeffer's Theorem 4.2 and the amenable-atom
construction preceding it imply both global minima. The arbitrary-support
exponent and the general local minimum of the largest multiplicity are the
two extensions beyond these sources. [Chapman et al., §3](https://arxiv.org/pdf/2411.17010v1#page=8)
· [Banister et al., pp. 110–111](https://doi.org/10.4064/cm108-1-9)
· [Baginski et al., pp. 55–56](https://www.numdam.org/item/JTNB_2008__20_1_45_0.pdf)

## Route

Put \(c=b/d\), \(r=\omega(x)\), and \(q=\omega(d)\). The membership criterion
for a positive nonunit is \(d\mid y\) and \(y\equiv1\pmod c\).
With \(L=\varphi(c)\), the \(L\)-th powers of \(d\) and all primes of \(x\)
are 1 modulo \(c\). If an atom had valuation at least \((L+1)v_p(d)\)
at every \(p\mid d\), it would split by extracting \(d^L\). For atoms
supported on the primes of \(x\) with total prime multiplicity at most
\(T\), each choice of a bounded coordinate therefore leaves \(r-1\)
coordinates with at most \(T+1\) choices. The heavier distinct atoms in
one factorization each consume more than \(T\) of the total budget
\(n\Omega(x)\). Taking \(T\) of order \(n^{1/r}\) gives the upper bound.

For the matching lower bound, minimize one required prime valuation among
the supported nonunits. Multiply a minimizer by arbitrary \(L\)-period shifts
in the other \(r-1\) coordinates. The fixed positive minimum forbids a
nonunit split. A box of side \(T\) consists of \(T^{r-1}\) distinct atoms
and consumes \(O(T^r)\) in each coordinate. For \(n\ge D T^r\) with a fixed
\(D>0\), the product divides \(x^n\) with a cofactor still divisible by
\(d\) and congruent to 1 modulo \(c\). Factoring this cofactor realizes
the whole box in one factorization. These bounds include \(r=1\), when
the box consists of one atom and the light count is independent of \(T\).

For \(q=1\), the required valuation is positive and uniformly bounded on
all atoms. Every factorization of \(x^n\) uses linearly many occurrences.
The budget \(n\Omega(x)\) implies that a fixed finite set of light atoms
accounts for linearly many of these occurrences. One of them occurs
linearly often. For \(q\ge2\), minimize one required valuation among
nonunits supported on the primes of \(d\) and translate in a different
required coordinate. If a seed atom cannot be removed while leaving
divisibility by \(d\), one required valuation already bounds the length
of every factorization. Otherwise absorb as many full periods of the
second prime as possible into the translated atom. The remaining
cofactor has bounded valuation at that prime and therefore bounded
factorization length. This proves the bound uniformly over all nonunits.

## Falsifier

A singular ACM and fixed nonunit for which any of the stated bounds fails
at arbitrarily large integer powers would refute the corresponding rate.
A box whose product divides the power but whose cofactor fails the residue
or required divisibility condition would invalidate the lower-bound step.

## Evidence

The resulting rates are \(L_0(n)=\Theta(n^{(r-1)/r})\), and
\(m_1(n),m_\infty(n)=\Theta(n)\) for \(q=1\) and \(\Theta(1)\) for
\(q\ge2\). Each bound holds at every sufficiently large integer \(n\).
The global upper bound depends only on the monoid and holds for all
nonunits. The formal endpoint represents the support rate by
\(n^{r-1}\le C_1L_0(n)^r\) and \(L_0(n)^r\le C_2n^{r-1}\) with positive
integer constants. Since \(r>0\), taking positive real \(r\)-th roots
gives exactly the displayed order. The extrema use multisets of actual
atoms and are attained. [Lean endpoint](../D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.lean)

## Triage

Theorem-level. The classification covers the full source domain at the
growth-rate scale of §3, including modulus \(c=1\) and prime support
of size one.

## ASSUMED-UNVERIFIED

The exact question wording is pinned to arXiv v1. The journal listing and
abstract were accessible, and the journal PDF returned HTTP 403 in source
review. The sources checked establish the attribution above. Priority
beyond those sources and exhaustive citation coverage remain unverified.
The later citing paper by Cyrusian et al. treats additive numerical
semigroups. [Cyrusian et al., arXiv:2503.12241v1](https://arxiv.org/abs/2503.12241v1)
