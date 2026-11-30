---
slug: casabella-danna-garcia-sanchez-ideal-length-interval
bibkey: casabelladannagarciasanchez2023apery
doi: 10.1007/s00009-023-02550-8
url: https://arxiv.org/abs/2302.09647v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.result
---

# Question 6.4 on lengths of a normalized ideal

## Problem

Casabella, D’Anna and García-Sánchez ask, “Given an ideal I of I₀(S), can we say something about the number of its factorizations in terms of irreducible elements in I₀(S)? Or even about the lengths of these factorizations? Is this set of lengths an interval?” The formal claim is the final sentence, universally quantified over numerical semigroups and their normalized ideals. [Question 6.4, arXiv v2, p. 19](https://arxiv.org/pdf/2302.09647v2#page=19)

| Source | Lean |
| --- | --- |
| A cofinite additive submonoid of the nonnegative integers | `S : AddSubmonoid ℕ` with finite complement |
| A normalized ideal | `Normalized S I` means $0\in I$ and $I+S=I$. Since $0\in S$, the paper's $I+S\subseteq I$ is equivalent to equality. |
| Irreducible in the sense of Lemma 5.4 | `IsIrreducible S I` requires a normalized nonunit and excludes a sum of normalized ideals each different from both $S$ and $I$. |
| Factorization length | `lengths S I` uses a finite list of irreducible normalized ideals, with Minkowski sum and unit $S$. Repeated factors are allowed. |
| Interval | Every natural number between two attained lengths is attained. |

## Motivation

The settling declaration is `D5.S3.Arith.NumericalSemigroups.CasabellaIdealLengthIntervalRefutation.result`. The issue records that both the witness and the proposed transfer were known before registration at 2026-11-30 23:12:56 UTC. The registration is retrospective for this witness. [Research issue #36857](https://github.com/the-omega-institute/trureturing/issues/36857)

## Gap

Completing finite supports with an infinite tail can hide finite sums at or above the conductor. An ideal can also absorb a nonunit summand. Excluding length three requires ruling out every list of source-irreducible ideals, including repeated factors and decompositions involving absorption.

## Route

Write $S_N=\{0\}\cup[N,\infty)$ and $\widehat A=A\cup[N,\infty)$. Every normalized ideal for $S_N$ contains the tail and is recovered from its finite prefix. If the target is $\widehat A$ and $2a<N$ for every $a\in A$, each factor's prefix is contained in $A$ because the other factor contains zero. The sum of any two prefix points is below $N$. This reflects binary sums, and induction reflects list sums by applying the same bound to the prefix of each remaining sum. Completion preserves sums of zero-containing supports.

The transfer preserves the unit and equality to the target, so it preserves and reflects the source irreducibility test. For a finite support, absorption of a positive summand would move its maximum strictly upward. Thus the source test on the bounded prefixes agrees with the finite atom test.

The finite support is
$U=\{0,1,3,4,9,10,12,13,22,23,25,26,31,32,34,35\}$.
It is the $(1,3,9,22)$ instance of Fan and Tringali's Proposition 4.10. The Lean certificate uses the possible maxima of two summands to bound their supports, verifies the divisor and atom lists by finite decisions, and verifies the allowed length transitions when an atom is appended. Induction on the factor list then accounts for every length. [Fan and Tringali, Proposition 4.10](https://doi.org/10.1016/j.jalgebra.2018.07.010)

## Falsifier

Take $S=S_{71}$ and $I=\widehat U$. The length-two prefixes are $\{0,9\}$ and $\{0,1,3,4,13,22,23,25,26\}$. The length-four prefixes are $\{0,1\}$, $\{0,3\}$, $\{0,9\}$ and $\{0,22\}$. Every prefix is completed with the tail at 71. The length set is exactly $\{2,4\}$.

## Evidence

`result` has the literal type `¬ claim`. The exact length computation is used in the proof through `witness_lengths`. The pinned Mathlib build checks the finite decisions in Lean, and both declarations have axiom dependencies `propext`, `Classical.choice` and `Quot.sound`. The paper supplies the statement and the finite example's provenance.

## Triage

The interval clause of Question 6.4 is refuted. Its broader counting and classification questions remain open in this dossier. Issue #36840 concerns lengths of irredundant intersections of irreducible numerical oversemigroups. Here the operation is Minkowski addition of normalized ideals of one fixed semigroup. [Separate intersection problem #36840](https://github.com/the-omega-institute/trureturing/issues/36840)

## ASSUMED-UNVERIFIED

Literature priority remains unresolved. The bounded screen recorded in #36857 covers the arXiv and journal versions and follow-up work on ideal classes, divisibility and lattices. It found no fixed-ideal counterexample within that scope. Zhang's SSRN abstract endpoint returned a browser challenge, so the full manuscript's treatment of Question 6.4 remains unverified. [Research issue #36857](https://github.com/the-omega-institute/trureturing/issues/36857) · [Zhang's manuscript record](https://ssrn.com/abstract=7429139)
