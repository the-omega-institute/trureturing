---
slug: nathanson-2026-problem14-infinite-spectrum
bibkey: nathanson2026sumintersections
doi: 10.48550/arXiv.2604.04781
url: https://arxiv.org/abs/2604.04781v3
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.result
---

# Nathanson Problem 14 — infinite sum intersection spectra

## Problem

Melvyn B. Nathanson asks in *Problems and results on intersections of product sets and sumsets in semigroups*:

> Problem 14. With respect to the additive abelian semigroup $\mathbb N_0$, is there an infinite set $X$ of positive integers with $1\in X$ such that $X\notin H_Q(\mathbb N_0)$?

The paper takes $Q$ to be infinite and requires the set of distinct family members $\{A_q:q\in Q\}$ to be infinite. It defines $hB=\{b_1+\cdots+b_h:b_i\in B\text{ for all }i=1,\ldots,h\}$ for positive $h$, allowing repetitions. With $A=\bigcap_{q\in Q}A_q$, the sum intersection set is $H(A_q)=\{h\in\mathbb N:hA=\bigcap_{q\in Q}hA_q\}$, where $\mathbb N=\{1,2,3,\ldots\}$. The master set $H_Q(\mathbb N_0)$ consists of all such spectra over the nonnegative integers. [arXiv:2604.04781v3, pp. 1–2 and 13](https://arxiv.org/pdf/2604.04781v3#page=13)

### Source correspondence

| Source clause | Lean counterpart |
| --- | --- |
| Additive semigroup $\mathbb N_0$ | `ℕ` with ordinary addition. |
| Infinite set of positive integers containing 1 | `X : Set ℕ`, `0 ∉ X` and `1 ∈ X`. The theorem permits all such sets, including infinite ones. |
| Arbitrary infinite index set | `(Q : Type*) [Infinite Q]`. |
| Infinitely many distinct sets | `A : Q → Set ℕ` with `(Set.range A).Infinite`. |
| Positive orders and exact $h$-fold sumsets | `0 < h` and `fold h B`, defined by sums over `Fin h`. |
| Membership of $X$ in $H_Q(\mathbb N_0)$ | Existence of such an `A` with `X = {h \| 0 < h ∧ fold h (⋂ q, A q) = ⋂ q, fold h (A q)}`. |

## Motivation

The theorem gives a negative answer for every infinite $Q$ and every infinite candidate $X$. In fact it realizes every positive spectrum containing $1$ over the same ambient semigroup $\mathbb N_0$. [Issue #46413](https://github.com/the-omega-institute/trureturing/issues/46413)

## Gap

An increasing construction must introduce failures at precisely the omitted orders, preserve the witnesses from earlier stages, and retain every required equality in the limit. The resulting pair must also extend to a family with infinitely many distinct members.

## Route

Start with $B=E=\{0\}$. Maintain $C=B\cap E$, a common maximum $M$, $0\in C$, and $hE=hC$ for $h\ge K$. At each omitted order $d\ge2$, choose $L>(K+d)M$, and write $w=d(d+1)L$. Adjoin both intervals $I=[dL,dL+M]$ and $J=[w+1,2(w+1)]$ to both sides. Adjoin $(d+1)L$ to $B$ and $w$ to $E$, giving the extended pair $B',E'$ and its common part $C'=C\cup I\cup J$.

Below $w$, a representation from $E'$ uses elements of $E\cup I$. If it includes a summand $x\in I$, each old summand $e\in E$ can be absorbed into the interval by replacing $x,e$ with $x+e,0$ when $x+e\le dL+M$, and with $x+e-M,M$ otherwise. This keeps the length and total fixed. If the representation uses only old elements, then for $h\ge K$ the stability invariant provides a common representation. For $h<K$, its total is less than $L$, so a representation on either side must also use only old elements.

At $w$, the $E'$ side attains the value by using $w$ and zero padding. The $B'$ side first attains it at order $d$, using $d$ copies of $(d+1)L$. All $B'$ summands at most $w$ are at most $(d+1)L$. The common side first attains it at order $d+1$, using $d+1$ copies of $dL$, since its summands at most $w$ are bounded by $dL+M$ and $d(dL+M)<w$. For values above $w$, the interval $J$ and zero padding provide all possible sums up to $2h(w+1)$. Thus exactly one new failure value is introduced, at order $d$, and the new stability threshold is $\max(K,d+1)$.

Every old failure witness is bounded by $KM$ via the stability invariant and the bound on the old summands. All new elements exceed $KM$. Thus old witnesses persist. Examine $d=2,3,\ldots$ and leave the stage fixed for $d\in X$. The increasing unions of the pairs realize $X$. Every finite tuple of summands in an increasing union occurs together at a finite stage, giving all required equalities in the limit. Every excluded order has a witness that cannot acquire a common representation from later elements.

Double both limiting sets. Doubling is injective and commutes with every exact fold. Keep both doubled sets and form infinitely many distinct supersets of the first by adjoining different odd singletons. These preserve the family's common intersection and the intersections of all its folded sets. A surjection $Q\to\mathbb N_0$, obtained from an embedding $\mathbb N_0\hookrightarrow Q$, transfers the family.

## Falsifier

An infinite positive $X$ containing $1$ for which no admissible family over some infinite $Q$ has spectrum $X$ would contradict the construction.

## Evidence

The settling declaration is `D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.result`. [Lean](../D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.lean) · [Blueprint Scribe](../Blueprint/D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.scribe.cs)

## Triage

Proved. Every set of positive integers containing $1$ is realized, including every infinite candidate in v3 Problem 14.

## ASSUMED-UNVERIFIED

Exhaustive literature completeness and worldwide priority remain ASSUMED-UNVERIFIED. The related arXiv:2604.18869v2 constructs arbitrary spectra across varying semigroups, while this result fixes the ambient semigroup to the nonnegative integers.
