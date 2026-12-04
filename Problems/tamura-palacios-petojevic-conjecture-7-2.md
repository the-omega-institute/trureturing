---
slug: tamura-palacios-petojevic-conjecture-7-2
bibkey: tamurapalaciospetojevic2026asymmetry
doi: 10.48550/arXiv.2612.03860
url: https://arxiv.org/abs/2612.03860v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Eccentric/ZhangTianSteinerTreeRadius
  - D5/S3/Combinatorics/Graph/Queries/BinaryTreeLeafDistance
---

# Tamura–Palacios–Petojević Conjecture 7.2

## Problem

> Let T be a tree of order n. Then, for every 1 ≤ k ≤ ⌊n/2⌋, we have Dₖ(T) ≤ Dₖ(Pₙ).

For a finite simple undirected tree, write $t_1\le\cdots\le t_n$ for the list of vertex transmissions $\sum_x d_T(v,x)$, with repetitions. The authors define $D_k(T)=\sum_{i=n-k+1}^{n}t_i-\sum_{i=1}^k t_i$, and $P_n$ is the path of order $n$. [Definition on printed p. 16](https://arxiv.org/pdf/2612.03860v1#page=16) · [Conjecture on printed p. 24](https://arxiv.org/pdf/2612.03860v1#page=24)

## Motivation

Theorem 6.2 recovers the total asymmetry index from a positive combination of the $D_k$. The complete family of comparisons therefore supplies an extremal result for the asymmetry index and restricts its equality cases.

The frozen `steinerDist_cut` theorem counts the edges that separate a nonempty terminal set in a tree. It motivates expressing each distance contribution through the cuts it crosses. The frozen `weighted_leaf_distance` theorem evaluates the sum of $2^{-d(x,y)}$ over the leaves $y$ of a complete binary tree for each starting vertex $x$ by splitting the leaf set into branches. The transmission problem asks for a sharp bound on an unweighted distance statistic across all tree shapes.

## Gap

The paper proves the cases $k=1,2$ for every admissible order in Lemma 7.1 and verifies orders 2 through 15 in Table 1. The remaining statement is uniform in both $n$ and $k$.

## Route

Center the transmissions at a minimizer and cap each centered height at the lower threshold, subtracting its excess above the upper threshold. A cut of size $s$ changes the transmission by $n-2s$. The positive part of the negative path-arm charge, divided by arm length, increases under lengthening at the same attachment height within the feasible range. This yields the splitting inequality for clipped charges and gives a nonnegative total charge at a centroid by induction. The path has zero total charge, and its tail selections give equality in the bound at the two thresholds.

## Falsifier

A certificate consists of a labeled tree on `0, ..., n−1` and an integer `k` with $1\le k\le\lfloor n/2\rfloor$. Verify that the simple edge list has $n-1$ edges and is connected. Compute every vertex transmission by breadth-first search, sort the resulting $n$ integers with multiplicity, and compute $D_k(T)$. For the path, compute the transmission at position $j$ as $j(j+1)/2+(n-1-j)(n-j)/2$ for $0\le j<n$ and take the same tail difference. A strict excess $D_k(T)>D_k(P_n)$ falsifies the conjecture. By the paper's first two cases and finite check, a counterexample must have $k\ge3$ and $n\ge16$.

## Evidence

The settling declaration is `D5/S3/Combinatorics/Graph/Distances/PathTransmission.tamura_path_maximum`, with the interpretation `D5/S3/Combinatorics/Graph/Distances/PathTransmission.transmissionSpread_eq_sortedTails`. The frozen comparison uses all Mathlib finite simple trees and every $1\le k\le\lfloor n/2\rfloor$. The sorted-tail theorem takes an antitone permutation of the entire vertex set. It proves that the two sorted sums agree with the maximum of the sum difference over two $k$-vertex selections, including tied transmissions. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/39939)

The §3.9 audits for all 25 authored public theorems remain unfinished. The 24 theorems listed in #39975 and `RootedTransmission.mem_childSide` make up this inventory. `mem_childSide` still needs a source-bound readout for the equivalence between child-side membership and membership in the chosen path's support, with variation, sensitivity, and observational dependence. [Registration obligations](https://github.com/the-omega-institute/trureturing/issues/39975)

## Triage

### What the settlement shows

Conjecture 7.2 is proved by the comparison and its sorted-tail interpretation. The threshold and charge argument covers every order and admissible index. The path attains the bound. Nonnegative charge at a centroid follows from the two arm inequalities and the exact edge increment.

By Theorem 6.2 and Lemma 7.1 of the paper, the comparison implies Conjecture 7.1, including path uniqueness for the full asymmetry index. Proposition 7.1 then gives path uniqueness for the hitting-time index. The corresponding Lean corollaries remain open.

## ASSUMED-UNVERIFIED

Completeness of the literature search is unverified.
