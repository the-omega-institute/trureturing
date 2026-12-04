---
slug: tamura-palacios-petojevic-conjecture-7-2
bibkey: tamurapalaciospetojevic2026asymmetry
doi: 10.48550/arXiv.2612.03860
url: https://arxiv.org/abs/2612.03860v1
triage: theorem
motivation_gids: []
---

# Tamura–Palacios–Petojević Conjecture 7.2

## Problem

> Let T be a tree of order n. Then, for every 1 ≤ k ≤ ⌊n/2⌋, we have Dₖ(T) ≤ Dₖ(Pₙ).

For a finite simple undirected tree, write $t_1\le\cdots\le t_n$ for the list of vertex transmissions $\sum_x d_T(v,x)$, with repetitions. The authors define $D_k(T)=\sum_{i=n-k+1}^{n}t_i-\sum_{i=1}^k t_i$, and $P_n$ is the path of order $n$. [Conjecture 7.2 and the definition on printed p. 16](https://arxiv.org/pdf/2612.03860v1#page=24)

## Motivation

Theorem 6.2 recovers the total asymmetry index from a positive combination of the $D_k$. The complete family of comparisons therefore supplies an extremal result for the asymmetry index and restricts its equality cases.

## Gap

The paper proves the cases $k=1,2$ for every admissible order in Lemma 7.1 and verifies orders 2 through 15 in Table 1. The remaining statement is uniform in both $n$ and $k$.

## Route

Center the transmissions at a minimizer and cap each centered height at the lower threshold, subtracting its excess above the upper threshold. A cut of size $s$ changes the transmission by $n-2s$. The positive part of the negative path-arm charge, divided by arm length, increases under lengthening at the same attachment height within the feasible range. This yields the splitting inequality for clipped charges and gives a nonnegative total charge at a centroid by induction. The path has zero total charge and attains both thresholds.

## Evidence

The formal comparison uses all Mathlib finite simple trees and every $1\le k\le\lfloor n/2\rfloor$. The sorted-tail theorem takes an antitone permutation of the entire vertex set. It proves that the two sorted sums agree with the maximum of the sum difference over two $k$-vertex selections, including tied transmissions. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/39939)

The escape audit is unfinished. [Registration obligations](https://github.com/the-omega-institute/trureturing/issues/39975)

## Triage

### What the settlement shows

Proved in the Lean modules. The threshold and charge argument yields the comparison for every order and admissible index. The path attains the bound. Nonnegative charge at a centroid follows from the two arm inequalities and the exact edge increment.

By Theorem 6.2 and Lemma 7.1 of the paper, the comparison implies Conjecture 7.1, including path uniqueness for the full asymmetry index. Proposition 7.1 then gives path uniqueness for the hitting-time index. These author implications apply to the proved comparison. Their formalization is open.

## ASSUMED-UNVERIFIED

Completeness of the literature search is unverified.
