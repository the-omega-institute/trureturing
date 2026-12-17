---
slug: kohen-2026-constant-term-cutoff-conjecture-13
bibkey: kohen2026linear
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf
triage: theorem
motivation_gids:
  - D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.result
---

# Kohen's Conjecture 13 on the constant-term cutoff

## Problem

Conjecture 13 in the journal article states the following.

> Proposition 12 holds for \(B_{P,p}=p^{\deg(P)}\) when \(P\) has one variable (\(r=1\)).

[Proposition 12 and Conjecture 13, p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf#page=9) · [ArXiv v1, Proposition 6 and Conjecture 1](https://arxiv.org/html/2503.21988v1#Thmclaim6)

### Statement echo

For every \(P\in\mathbb Z[X,X^{-1}]\) and every natural prime \(p\),
if there exists \(n\in\mathbb N\) with \(p\mid [X^0]P^n\), then
there exists \(n_0\in\mathbb N\) with \(n_0<p^{\deg(P)}\) and
\(p\mid [X^0]P^{n_0}\). The polynomial is an integer Laurent
polynomial in one variable, and divisibility is over the integers.
Section 1.1 says that “\(\deg Q\) denotes the largest absolute value of
any exponent on any single variable in \(Q\)” and calls
\(\operatorname{ct}[Q]\) “the constant term of \(Q\)”.
Use degree zero for the empty support. The counterexample has nonempty support and therefore also
refutes the claim restricted to nonzero polynomials.
[Section 1.1, p. 3](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf#page=3)

## Motivation

A cutoff makes the question of whether zero occurs modulo \(p\)
decidable by a prefix search. The conjectured cutoff would reduce that
prefix to \(p^{\deg(P)}\) terms in one variable.

## Gap

The exact target is the proposed numerical bound in the journal
conjecture. The bounded literature screen linked to issue #43309 found
no prior instance of the counterexample among the sources inspected.
[Issue #43309](https://github.com/the-omega-institute/trureturing/issues/43309)

## Route

Take \(P=X^{-2}+1+X^3\) and \(p=2\). Its support is \(\{-2,0,3\}\),
so its degree is three and the conjectured strict cutoff is eight.
With \(S=1+X^2+X^5\), the identity \(P=X^{-2}S\) gives
\([X^0]P^n=[X^{2n}]S^n\) for every natural \(n\).
Writing \(c_{n,j}=[X^j]S^n\), multiplication by \(S\) gives
\(c_{n+1,j}=c_{n,j}+c_{n,j-2}+c_{n,j-5}\), with all negative-index
coefficients zero and initial row \(c_{0,j}=[j=0]\).

The constant terms at indices zero through seven are
\(1,1,1,1,1,11,61,211\). Each is odd. At index fifteen the coefficient
is \(665666=2\cdot332833\), so this index supplies the premise and
the entire prefix misses the required zero.

## Falsifier

For this counterexample, a degree other than three, an even constant
term at any index from zero through seven, or an odd constant term at
fifteen would defeat the corresponding proof obligation.

## Evidence

The Lean definition `claim : Prop` encodes both existential natural
indices, the natural prime and the strict bound. Its result
`D5.S3.ArithUnits.KohenConstantTermCutoffRefutation.result : ¬ claim`
uses the integer Laurent coefficient at exponent zero, a proved shift
to ordinary polynomial coefficients and exact integer arithmetic.
The public result is the designated refutation result (`basis=refutes`)
and is exempt from four-slot escape registration under CLAUDE.md §3.9.
[Lean source](../D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.lean)

## Triage

The whole Conjecture 13 assertion, also Conjecture 1 in arXiv v1, is
refuted by the Lean result. Its admission basis is
`open-problem-resolution` for issue #43309.
[Issue #43309](https://github.com/the-omega-institute/trureturing/issues/43309)

### What the settlement shows

At degree three and prime two, the existence of an even term can
coexist with an entirely odd prefix of length \(2^3\). The proposed
power-of-prime bound therefore fails even for a trinomial with all
coefficients equal to one. For this polynomial and prime, the strict
cutoff sixteen suffices because index fifteen is included. The
existential finite bound in Proposition 12 still applies with its
original scope. Theorem 14 takes the existence of a divisible term as
its premise, which holds here, so its conclusion about frequency one
continues to apply. A sharp universal cutoff remains open in this
settlement. [Journal, §4](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf#page=9)

## ASSUMED-UNVERIFIED

Priority and exhaustive literature coverage remain unverified beyond
the bounded screen for issue #43309.
