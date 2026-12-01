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
· [Library note](../Library/Semigroups/chapman2024plengths.md)

Fix positive integers \(a,b\) with \(a^2\equiv a\pmod b\) and
\(d=\gcd(a,b)>1\). The monoid contains 1 and precisely the integers
\(y>1\) with \(y\equiv a\pmod b\). An atom is a nonunit with no product
decomposition into two nonunits. For a fixed \(x>1\) in the monoid, every
factorization of \(x^n\) is a finite multiset of its atoms with product \(x^n\).
Write \(L_0(n)\) for the maximum number of distinct entries, \(m_1(n)\) for
the minimum multiset cardinality, and \(m_\infty(n)\) for the minimum of
the largest multiplicity, each extremized over the entire factorization set.

The source's \(0\)-length counts the indices with positive multiplicity,
\(\ell_0(z)=|\{i:z_i>0\}|\). Equation (1.1) lists distinct atoms with positive
multiplicities. Section 3 also permits zero coordinates. Omitting those
coordinates recovers the representation in (1.1) and agrees with the proof
of Proposition 3.7, which counts the distinct atoms present.
[Equation (1.1) and \(p\)-length, arXiv v1, pp. 1–2](https://arxiv.org/pdf/2411.17010v1#page=1)
· [§3, p. 8](https://arxiv.org/pdf/2411.17010v1#page=8)
· [Proposition 3.7, p. 11](https://arxiv.org/pdf/2411.17010v1#page=11)

## Motivation

Prime exponent coordinates identify the loss of one free coordinate in
every singular ACM atom. The relevant rank is the number of distinct primes
of the fixed element. Atomic factorizations of a single power impose a
shared sum constraint on each coordinate.

## Gap

In the local case \(d=p^k\), the proof of Banister, Chaika, Chapman, and
Meyerson's Theorem 2.4(1) bounds the valuation of every atom \(u\) by
\(k\le v_p(u)\le k+t-1\), where \(t\) is the least positive integer with
\(p^t\in M_{a,b}\). Summing valuations in a factorization of \(x^n\) gives
the linear growth of the minimum ordinary length.
[Banister et al., *Colloq. Math.* 108(1) (2007), pp. 110–111](https://www.impan.pl/shop/en/publication/transaction/download/product/87241#page=6)

In the global case, \(d\) has at least two distinct prime divisors. Banister
et al.'s Theorem 2.3 directly bounds the minimum ordinary length by a
monoid-wide constant \(B\). For each nonunit \(y\),
\(1\le\ell_\infty^m(y)\le\ell_1^m(y)\le B\), so both global rates follow
as \(\Theta(1)\) along powers of any fixed nonunit. An earlier general bound
also specializes to this case. With the primes of \(d\) as the distinguished
primes in Geroldinger and Halter-Koch's Definition 5.1, take the ambient
monoid of positive integers coprime to \(b/d\). Use congruence modulo
\(b/d\) on the factors also coprime to \(d\), and take the period parameter
to be a positive multiple of \(\varphi(b/d)\) at least as large as every
required valuation of \(d\). Every nonunit has the full distinguished
support. It is the only nonempty essential support, so the valuation sum
in Proposition 5.6(1)'s upper bound is empty.
[Banister et al., Theorem 2.3, p. 109](https://www.impan.pl/shop/en/publication/transaction/download/product/87241#page=5)
· [Geroldinger and Halter-Koch, *Acta Arith.* 112(3) (2004), Definition 5.1, p. 281](https://www.impan.pl/shop/en/publication/transaction/download/product/82302#page=19)
· [Proposition 5.6(1), pp. 286–287](https://www.impan.pl/shop/en/publication/transaction/download/product/82302#page=24)

Baginski, Chapman, and Schaeffer's Theorem 4.2 also gives a uniform bound on
the minimum ordinary length. Its proof uses an atom supported on the primes
of \(d\) that remains irreducible when multiplied by a selected prime raised
to any nonnegative multiple of its order modulo \(b/d\). The global proof
below follows this amenable-atom argument.
[Baginski et al., *J. Théor. Nombres Bordeaux* 20(1) (2008), construction, p. 55](https://www.numdam.org/item/JTNB_2008__20_1_45_0.pdf#page=12)
· [Theorem 4.2, p. 56](https://www.numdam.org/item/JTNB_2008__20_1_45_0.pdf#page=13)

Chapman et al.'s Example 3.3 gives the bounded minima in \(M_{6,6}\), and
Theorem 3.5 gives the linear minima for a family in \(M_{4,6}\).
Propositions 3.6–3.7 give the support exponents for \(x=28,40,70\). The
classification extends these results to the support exponent for arbitrary
prime support and the linear minimum largest multiplicity for all local
ACMs. [Chapman et al., arXiv v1, §3, pp. 9–11](https://arxiv.org/pdf/2411.17010v1#page=9)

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

For \(q=1\), the valuation bounds above force linearly many occurrences
in every factorization of \(x^n\).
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

The exact question wording and locators refer to arXiv v1. The journal
listing supplies the issue metadata and abstract. The publisher PDF
returns HTTP 403, leaving the version-of-record wording unverified.
Priority beyond the cited sources remains unverified.
The later citing paper by Cyrusian et al. treats additive numerical
semigroups. [Cyrusian et al., arXiv:2503.12241v1](https://arxiv.org/abs/2503.12241v1)
