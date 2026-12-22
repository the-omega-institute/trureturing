---
slug: nathanson-2026-problem13-finite-spectrum
bibkey: nathanson2026sumintersections
doi: 10.48550/arXiv.2604.04781
url: https://arxiv.org/abs/2604.04781v3
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.result
---

# Nathanson Problem 13 — finite sum intersection spectra

## Problem

Melvyn B. Nathanson asks in *Problems and results on intersections of product sets and sumsets in semigroups*:

> Problem 13. With respect to the additive abelian semigroup $\mathbb N_0$, is there a finite set $X$ of positive integers with $1\in X$ such that $X\notin H_Q(\mathbb N_0)$?

The paper takes $Q$ to be infinite and requires the set of distinct family members $\{A_q:q\in Q\}$ to be infinite. Its sumset $hB$ uses exactly $h$ summands from $B$, with repetitions allowed. [arXiv:2604.04781v3, pp. 1–2 and 13](https://arxiv.org/pdf/2604.04781v3#page=13)

### Source correspondence

| Source clause | Lean counterpart |
| --- | --- |
| Additive semigroup $\mathbb N_0$ | `ℕ` with ordinary addition. |
| Finite set of positive integers containing 1 | `X : Set ℕ`, `X.Finite`, `0 ∉ X` and `1 ∈ X`. |
| Arbitrary infinite index set | `(Q : Type*) [Infinite Q]`. |
| Infinitely many distinct sets | `A : Q → Set ℕ` with `(Set.range A).Infinite`. |
| Positive orders and exact $h$-fold sumsets | `0 < h` and `fold h B`, defined by sums over `Fin h`. |
| Membership of $X$ in $H_Q(\mathbb N_0)$ | Existence of such an `A` with `X = {h \| 0 < h ∧ fold h (⋂ q, A q) = ⋂ q, fold h (A q)}`. |

## Motivation

The theorem gives a negative answer for each infinite $Q$ by realizing every finite candidate $X$. It keeps the ambient semigroup fixed to $\mathbb N_0$. [Issue #46405](https://github.com/the-omega-institute/trureturing/issues/46405)

## Gap

Independent digit tests must combine under ordinary addition up to a prescribed bound. The construction also needs a witness valid at every larger order and an infinite-range family that preserves the two-set test.

## Route

Choose an upper bound $H$ for $X$. For an excluded $d\in[2,H]$, put $t=d(d+1)$ and $L=t+1$. Start with $C=\{0,d\}\cup[L,2L]$ and add $d+1$ on one side and $t$ on the other. Below $t$, divisibility by $d$ forces common sums to use only $0$ and $d$. The value $t$ appears on both sides at order $d$, and it first appears in the common sumset at order $d+1$. The interval and zero padding cover every possible common sum above $t$.

Successive packings send a low coordinate $a$ and a high coordinate $b$ to $a+Mb$. At each stage the radix $M$ exceeds all low-coordinate sums of orders up to $H$, so the packed intersection test is equivalent to the conjunction of the coordinate tests. The least significant coordinate uses $\{0,1\}$ and $\{0,H+1\}$, which have common part $\{0\}$. It preserves the bounded tests. For every $h>H$, zero padding makes $H+1$ an $h$-fold sum on both sides, while all $h$-fold sums from the common set are divisible by this radix.

The resulting finite pair has spectrum $X$. Retain both sets, then adjoin distinct singletons outside the first set to obtain infinitely many distinct supersets of it. The intersections of the original sets and of their folded sets are unchanged by these supersets. A surjection $Q\to\mathbb N$, obtained from an embedding $\mathbb N\hookrightarrow Q$, transfers the family to $Q$.

## Falsifier

A finite positive $X$ containing $1$ for which no admissible family over some infinite $Q$ has spectrum $X$ would contradict the construction.

## Evidence

The settling declaration is `D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.result`. [Lean](../D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.lean) · [Blueprint](../Blueprint/D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.md)

## Triage

Proved. Every finite positive spectrum containing $1$ is realized. The infinite-target question in v3 Problem 14 remains outside this theorem.

## ASSUMED-UNVERIFIED

Exhaustive literature completeness and worldwide priority remain ASSUMED-UNVERIFIED. The related arXiv:2604.18869v2 constructs arbitrary spectra across varying semigroups, while this result fixes the ambient semigroup to the nonnegative integers.
