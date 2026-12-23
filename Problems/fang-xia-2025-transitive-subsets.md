---
slug: fang-xia-2025-transitive-subsets
bibkey: fangxia2025tiling
doi: 10.48550/arXiv.2506.00360
url: https://arxiv.org/abs/2506.00360v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.result
---

# Fang–Xia Conjecture 4.2 on transitive subsets

## Problem

Conjecture 4.2 asserts that there is a threshold $N$ such that for every $n\ge N$, every $\lfloor(n-2)/2\rfloor$-transitive subset $Y$ of $S_n$ equals $A_n$ or $S_n$. For $k$-transitivity, Definition 1.3 requires one positive integer $r$ such that exactly $r$ permutations in $Y$ carry $P$ to $Q$ for every pair $P,Q$ of ordered set partitions of shape $(n-k,1^k)$. [Definition 1.3](https://arxiv.org/html/2506.00360v3#S1.Thmtheorem3) · [Conjecture 4.2](https://arxiv.org/html/2506.00360v3#S4.Thmtheorem2)

The formal `claim` quantifies over arbitrary subsets of permutations of `Fin n` and counts the permutations in each source and target `HookPartition` pair directly using `HookPartition.Sends`. The natural-number expression `(n - 2) / 2` agrees with the paper's floor for all $n\ge2$, which suffices for an eventual statement. [Issue #41346](https://github.com/the-omega-institute/trureturing/issues/41346)

## Motivation

The paper uses Corollary 1.6 and Theorem 1.7 to deduce that a tiling by either transposition set would supply a subset with the stated transitivity distinct from $A_n$ and $S_n$. The proposed classification would therefore rule out both tilings in sufficiently large degree. [Section 4](https://arxiv.org/html/2506.00360v3#S4)

## Gap

The classification asks about arbitrary subsets. A counterexample in one degree can be excluded by increasing $N$, so the refutation requires examples in arbitrarily large degrees.

## Route

Fix a point $p$ and let $Y$ consist of the even permutations fixing $p$ and the odd permutations moving $p$. When $k+3\le n$, two distinct points lie outside any given source tuple and are different from $p$. Right multiplication by their transposition preserves every prescribed image and the image of $p$, reverses sign, and pairs the completions inside $Y$ with those outside $Y$. Every pair of ordered tuples of distinct points has a permutation extending the prescribed correspondence. Composing on either side with permutations that identify the source and target tuples gives a bijection between full completion sets for any two pairs. Thus every pair has the same positive number of completions in $Y$, exactly half the full count.

## Falsifier

In a fixed degree, an ordered partition pair with no completion in $Y$, two ordered partition pairs with different counts in $Y$, or equality of $Y$ with $A_n$ or $S_n$ would rule out the proposed subset in that degree.

## Evidence

The last $k$ blocks give the ordered singleton points, and the first block is their complement. Specifying all singleton images determines the image of the first block because the permutation is a bijection on the whole point set. Each completion counted for the tuple pair is therefore exactly one permutation counted for the partition pair.

A transposition moving $p$ belongs to $Y$ and is odd. A transposition fixing $p$ lies outside $Y$. These distinguish $Y$ from $A_n$ and $S_n$, respectively. For every $n\ge4$, the conjectured $k=\lfloor(n-2)/2\rfloor$ satisfies $k+3\le n$. Taking $n=\max(N,4)$ contradicts any proposed threshold in `D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.result`.

## Triage

The same construction supplies examples throughout the range $k+3\le n$, which includes the conjectured $k$ in every degree from four onward.

### What the settlement shows

Uniform positive counts on ordered set partitions permit both parities to occur in a proper subset. The two classes named in the conjecture still have the stated transitivity. All full completions count for $S_n$, and swapping two unused source points pairs even and odd completions, giving $A_n$ half the count.

Taking the empty tuple in the same pairing gives $|Y|=n!/2$. Each transposition set in Conjecture 4.1 has more than two elements for $n\ge4$. A tiling partner must have size $n!$ divided by the size of the transposition set, so this $Y$ is too large to tile with either set. [Conjecture 4.1](https://arxiv.org/html/2506.00360v3#S4.Thmtheorem1)

## ASSUMED-UNVERIFIED

Publication priority for the counterexample is unverified. Ruling out the tilings in Conjecture 4.1 requires more than the stated transitivity.
