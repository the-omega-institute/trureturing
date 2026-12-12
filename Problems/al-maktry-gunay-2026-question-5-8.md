---
slug: al-maktry-gunay-2026-question-5-8
bibkey: almaktrygunay2026triangular
doi: 10.48550/arXiv.2612.15468
url: https://arxiv.org/abs/2612.15468v1
triage: theorem
motivation_gids:
  - D5/S3/Algebra/OrderedNullPolynomialRefutation.result
---

# Al-Maktry–Günay Question 5.8 — ideal closure of ordered scalar null polynomials

## Problem

> Question 5.8. Let $k \ge 3$, let $R$ a commutative ring, and let $A$ be a non-commutative $R$-algebra. Is $N_R^{(k)}(A)$ an ideal of $R[x_1, \ldots, x_k]$?

Amr Ali Abdulkader Al-Maktry and Gülizar Günay, *Scalar polynomial functions of triangular matrices over finite fields*, arXiv:2612.15468v1, p. 18. [Convention 5.1](https://arxiv.org/pdf/2612.15468v1#page=16) · [Definition 5.6 and Question 5.8](https://arxiv.org/pdf/2612.15468v1#page=18)

| Source clause | Lean counterpart |
| --- | --- |
| Every number of variables $k \ge 3$ | `∀ (k : ℕ), 3 ≤ k → …` with indices `Fin k` |
| Every commutative $R$ and noncommutative $R$-algebra $A$ | `∀ (R B : Type) [CommRing R] [Ring B] [Algebra R B], (∃ x y : B, x * y ≠ y * x) → …` |
| Commutative scalar polynomials | `MvPolynomial (Fin k) R` |
| Substitution in increasing variable order | `orderedEval x p` sums `algebraMap R B c` times the product of `List.ofFn (fun i => x i ^ m i)` over the exponent vectors and coefficients of `p` |
| Vanishing for every tuple | `{p \| ∀ x : Fin k → B, orderedEval x p = 0}` |
| Null set is an ideal | Existence of an `Ideal (MvPolynomial (Fin k) R)` with that set as its carrier |
| Proposed ideal property and its negation | `Question58 : Prop` and `result : ¬ Question58` |

The shift from paper indices $1,\ldots,k$ to Lean indices $0,\ldots,k-1$ preserves factor order. The closed claim uses `Type` for its two carriers. The small algebra over `ZMod 2` suffices to refute the published universal assertion.

## Motivation

Theorem 5.7 gives the two-variable ideal property for arbitrary algebras. Theorem 6.6 gives it for full upper triangular matrix algebras over finite fields. In three variables multiplication by the middle variable can insert a factor between two portions of an ordered evaluation. [Theorem 5.7](https://arxiv.org/pdf/2612.15468v1#page=18) · [Theorem 6.6](https://arxiv.org/pdf/2612.15468v1#page=23)

## Gap

The cited two-variable and triangular-matrix results leave open the ideal property for arbitrary noncommutative algebras in three variables. The bounded arXiv title and subject searches, GitHub issue and PR searches, and repository searches recorded in #43780 identified no exact prior settlement in the searched scope. [#43780](https://github.com/the-omega-institute/trureturing/issues/43780)

## Route

Over $\mathbb F_2$, keep the two vertex paths, the distinct proper positive-length factors of $P=\mathtt{uuabuuab}$ and $Q=\mathtt{uabababu}$, and their common top coordinate. Here $u$ loops at vertex 0, $a$ goes from 0 to 1, and $b$ goes from 1 to 0. The Lean ring is defined directly on the 43 coordinates by sums over path cuts, with the common top coordinate collecting the interior cuts of both words and a single cut at either endpoint. The coefficient proofs give an associative unital ring with a central scalar map, and the vertex-0 idempotent fails to commute with the basis vector for $a$.

Let $p(T)=(T^2+T)^4$ and $F=p(x_1)p(x_3)$. For arbitrary $s$, $s^2+s$ has zero degree-zero part, so $p(s)$ starts in degree four. In the product $p(s)p(t)$ only the cuts $\mathtt{uuab}\mid\mathtt{uuab}$ and $\mathtt{uaba}\mid\mathtt{babu}$ can contribute. Each half has all three arrows. Its coefficient is the product of the three corresponding degree-one coefficients of the quadratic, since every coefficient is idempotent in $\mathbb F_2$. The two terms cancel, proving $F$ null for every tuple.

For $s=u+a+b$ and the vertex-0 idempotent $e_0$, ordered evaluation gives $(x_2F)(s,e_0,s)=p(s)e_0p(s)$. The insertion keeps the cut of $P$ at vertex 0 and deletes the cut of $Q$ at vertex 1, leaving the top basis vector. Its top coefficient is one, so the null set fails ideal closure.

## Falsifier

It suffices to give an associative unital noncommutative algebra with central scalars, a polynomial that vanishes on every tuple under Convention 5.1, and a multiple with a nonzero ordered evaluation on a tuple in the same algebra. The null polynomial and its multiple must use coefficients in the commutative scalar ring.

## Evidence

The designated declaration is `D5.S3.Algebra.OrderedNullPolynomialRefutation.result`. Its finite structure checks cover cut lists, their degrees, and the separating coordinates. Its nullness argument quantifies over arbitrary inputs and applies filtration and characteristic-two cancellation. The result settles the universal question at $k=3$. The dossier records only this formal endpoint. [#43780](https://github.com/the-omega-institute/trureturing/issues/43780)

## Triage

Tier 1. The three-variable example refutes the universal assertion and leaves the paper’s restricted positive cases intact.

## ASSUMED-UNVERIFIED

OpenAlex indexed zero citations and rate-limited the forward-list request. Worldwide priority and exhaustive literature coverage remain unverified. [OpenAlex](https://openalex.org/W7250201827)
