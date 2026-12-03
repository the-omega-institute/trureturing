---
slug: grytczuk-pawlik-pleszczynski-shuffle-permutation-cover
bibkey: grytczuk2024variations
doi: 10.48550/arXiv.2308.13882
url: https://arxiv.org/abs/2308.13882v2
triage: theorem
motivation_gids:
  - D5/S1/Words/ShufflePermutationCover.result
---

# The linear bound for shuffle permutation covers

## Problem

Grytczuk, Pawlik and Pleszczyński state Conjecture 3 in §2.4, “Large alphabets and canonical words,” printed p. 8 of v2. The same conjecture appears in §2.3, printed p. 6 of v1.

> For every $k \in \mathbb{N}$ there exists a constant $c_k$ such that $m_k(n) \leqslant c_k n$ for all $n \geqslant 1$.

A word is even when each letter has even multiplicity. A shuffle split partitions the positions of a length-$2n$ word into two complementary $n$-element sets, read in increasing order. The resulting subwords $U,V$ are $\gamma$-similar when $U=\gamma(V)$ or $V=\gamma(U)$, where $\gamma(W)_i=W_{\gamma(i)}$. The number $m_k(n)$ is the minimum size of a family of permutations of the $n$ half-word positions that covers every even word of length $2n$ over the fixed $k$-letter alphabet. The opening “length $n$” for $E_n$ in §2.4 conflicts with §2.1 and with Proposition 2, which computes $m_2(2)$ using AABB, ABAB and ABBA. [arXiv v2](https://arxiv.org/pdf/2308.13882v2#page=8) · [arXiv v1](https://arxiv.org/pdf/2308.13882v1#page=6)

## Motivation

Theorem 2 gives a linear covering family for the binary alphabet using cyclic shifts. Conjecture 3 asks whether a linear-size family of arbitrary permutations suffices for every fixed alphabet. The same paper's Conjecture 2 asks specifically about dihedral permutations on ternary words. [Primary text](https://arxiv.org/pdf/2308.13882v2) · [Conjecture 2](https://github.com/the-omega-institute/trureturing/pull/39052)

## Gap

The checked sources did not yield an earlier exact refutation. The separately published *More Variations on Shuffle Squares* states a Conjecture 3 about cutting distance. Left to Solve records a ternary dihedral counterexample to Conjecture 2 of the source paper. Later work on nest-free graphs also studies cutting distance. Other checked papers study ternary deletion distance and binary shuffle roots. A reported related parity-counting discussion on ProbXiv could not be retrieved directly. [Planning issue #39316](https://github.com/the-omega-institute/trureturing/issues/39316) · [Left to Solve refutation of Conjecture 2](https://github.com/lefttosolve2/open-math-agents/pull/45452) · [More Variations on Shuffle Squares](https://doi.org/10.3390/sym15111982) · [Nest-free graphs](https://arxiv.org/abs/2503.22043) · [Ternary deletion distance](https://doi.org/10.26493/1855-3974.3211.86d) · [Binary shuffle roots](https://doi.org/10.3390/sym17020305)

## Route

At $k=8,\ n=m+3$, grouping half-words by their 256 letter-count parity vectors gives one class with at least $8^m$ half-words. Ordered pairs in this class give at least $64^m$ even words by concatenation. A permutation in $X$, the first position set, its sequence of letters and the orientation of similarity determine each covered word. Counting these data gives at most $2|X|32^n$ covered words.

## Falsifier

A cover of size at most $Cn$ would imply $2^m\leqslant 65536 C(m+3)$. For $t=65536C+4$, take $m=2t$. The inequality $2t^2+1\leqslant 2^{2t}$ gives a contradiction.

## Evidence

In Lean, `Fin (n+n) → Fin k` is the word carrier. `Similar` uses the increasing enumerations of a finset and its complement and checks both similarity equations. In `claim`, a single $C$ follows the alphabet size $k$ and precedes every positive $n$. Each family $X$ follows $n$ and precedes the universal quantifier over even words. The inequality on `X.card` expresses the bound on the minimum since the set of all permutations is a cover. Natural constants suffice by rounding up. The theorem is `result : ¬ claim`. [Lean](../D5/S1/Words/ShufflePermutationCover.lean) · [Blueprint](../Blueprint/D5/S1/Words/ShufflePermutationCover.md)

## Triage

- **Lean-verified.** The full Conjecture 3 is false via a fixed eight-letter alphabet and unbounded half-lengths.
- **Consequence of the counting estimates.** For $n=m+3$, any eight-letter cover has $65536|X|\geqslant 2^m$. The two estimates used inside the proof supply this exponential lower bound.
- **Open here.** The proof leaves the growth of ternary permutation covers undetermined.

## ASSUMED-UNVERIFIED

Publication priority is unverified. The ProbXiv discussion's exact statement and date have not been verified from a retrievable source.
