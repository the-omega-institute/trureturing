---
bibkey: kohen2026linear
authors: Nadav Kohen
year: 2026
title: "A Linear Representation for Constant Term Sequences mod p^a with Applications to Uniform Recurrence"
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf
claim: "Conjecture 13 asserts that for every univariate Laurent polynomial P with integer coefficients and every natural prime p, if p divides the integer constant term of P^n for some natural index n, then p divides the constant term of P^n0 for some natural index n0 strictly below p raised to deg(P)."
strata_touched:
  - D5/S3/ArithUnits/KohenConstantTermCutoffRefutation
license: citation-only
triage: anchor
---

# Kohen's univariate constant-term cutoff

Nadav Kohen, *A Linear Representation for Constant Term Sequences mod
\(p^a\) with Applications to Uniform Recurrence*, Journal of Integer
Sequences 29 (2026), Article 26.4.2.
[Journal article](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.html)

## Verified locator

Section 1.1, printed and PDF page 3, fixes integer Laurent coefficients
and says that “\(\deg Q\) denotes the largest absolute value of any
exponent on any single variable in \(Q\)”. It calls \(\operatorname{ct}[Q]\)
“the constant term of \(Q\)”. [Journal PDF](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf) · [Section 1.1, p. 3](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf#page=3)

Section 4, printed and PDF page 9, states Proposition 12 for any Laurent
polynomial and prime. The existence of an index \(n\in\mathbb N\)
with \(p\mid\operatorname{ct}[P^n]\) implies the existence of such an
index \(n_0<B_{P,p}\). The immediately following conjecture specifies
the bound in one variable.

> Proposition 12 holds for \(B_{P,p}=p^{\deg(P)}\) when \(P\) has one variable (\(r=1\)).

[Proposition 12 and Conjecture 13, p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf#page=9)

ArXiv v1 gives the same definitions and implication in Section 1.1 and
Proposition 6. Its Conjecture 1 specifies the same strict cutoff.
[ArXiv v1, §1.1](https://arxiv.org/html/2503.21988v1#S1.SS1) · [Proposition 6](https://arxiv.org/html/2503.21988v1#Thmclaim6) · [Conjecture 1](https://arxiv.org/html/2503.21988v1#Thmconj1)

## Formal scope

In one variable the exponent set lies in \(\mathbb Z\). Take the maximum
absolute exponent over the finite support, using zero for the empty
support. The coefficient of exponent zero in \(P^n\) is computed over
\(\mathbb Z\), where the prime dividing it is the integer image of
a natural prime. The conjecture includes every such polynomial and
prime and allows zero for either natural index. The counterexample uses
\(P=X^{-2}+1+X^3\) and \(p=2\).
