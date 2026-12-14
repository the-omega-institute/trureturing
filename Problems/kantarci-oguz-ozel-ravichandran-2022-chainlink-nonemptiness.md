---
slug: kantarci-oguz-ozel-ravichandran-2022-chainlink-nonemptiness
bibkey: kantarcioguzozelravichandran2022chainlink
doi: 10.48550/arXiv.2211.08382
url: https://arxiv.org/abs/2211.08382v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Convex/ChainlinkCriterion.nonempty_iff
---

# Nonemptiness of chainlink polytopes

## Problem

Kantarcı Oğuz, Özel and Ravichandran ask for an exact nonemptiness criterion immediately after Lemma 6.1 in *Chainlink Polytopes and Ehrhart-Equivalence*. Definition 3.1 imposes $0\le x_i\le a_i$ and $x_i-x_{i+1}\le a_i-\ell$ with cyclic indices for a composition $a$ and a nonnegative link parameter $\ell$. Indexing the same coordinates from zero identifies them with $\mathrm{Fin}(s)$. The total $n$ of the composition is $\sum_i a_i$. [Definition 3.1](https://arxiv.org/pdf/2211.08382v1#page=6) · [Question after Lemma 6.1](https://arxiv.org/pdf/2211.08382v1#page=16)

## Motivation

The authors give $s\ell\le\sum_i a_i$ as a necessary condition. Short blocks can obstruct feasibility even at equality. For example, $a=(1,1,7)$ and $\ell=3$ satisfy the full-cycle bound, but the link from the first coordinate to the second forces $x_1\ge x_0+2\ge2$ while $x_1\le1$.

## Gap

For $s\ge1$, arbitrary real $a_i$ and real $\ell$, the criterion consists of the full-cycle bound and all block bounds

$$
s\ell\le\sum_{i=0}^{s-1}a_i,
\qquad
k\ell\le\sum_{r=0}^{k}a_{i-r}\quad(0\le k<s, i\in\mathrm{Fin}(s)).
$$

The $k=0$ bounds enforce nonnegative capacities and are automatic for a composition. Under the criterion, the coordinatewise least feasible point is

$$
x_i^*=\max_{0\le k<s}\left(k\ell-\sum_{r=1}^{k}a_{i-r}\right).
$$

The literature note gives the exact correspondence with the classical difference-constraints theorem and with Lindley’s recursion. [Source and precedents](../Library/Convexity/kantarcioguzozelravichandran2022chainlink.md)

## Route

Summing the links cancels the coordinates and gives the cycle bound. Chaining $k$ links from $i-k$ to $i$ shows that any feasible $x_i$ dominates the corresponding term in the maximum. The upper bound $x_i\le a_i$ then gives the block bound. Conversely, the block bounds give $x_i^*\le a_i$ and the empty path gives $0\le x_i^*$. Extend a maximizing path at $i$ by one link. A short extension contributes to the maximum at $i+1$. A full-cycle extension has weight $s\ell-\sum_i a_i\le0$ and is bounded above by the empty-path term. This verifies the successor inequality. The same path lower bounds give leastness.

## Falsifier

A feasible vector violating either bound, or parameters meeting both bounds for which the proposed maximum violates a defining inequality or exceeds a feasible coordinate, would refute the corresponding conclusion. For $s=1$ the defining link is a self-loop. Feasibility is equivalent to $0\le a_0$ and $\ell\le a_0$, and the maximum is zero.

## Evidence

`nonempty_iff` supplies the criterion and `isLeast_leastPoint` supplies the explicit least point for every nonempty instance. The following Lean statement gives the exact proposition for the nonemptiness binding in Reg. [Lean source](../D5/S3/Geometry/Convex/ChainlinkCriterion.lean) · [Blueprint Scribe](../Blueprint/D5/S3/Geometry/Convex/ChainlinkCriterion.scribe.cs)

```lean
import D5.S3.Geometry.Convex.ChainlinkCriterion

open scoped BigOperators
open D5.S3.Geometry.Convex.ChainlinkCriterion

example {s : ℕ} [NeZero s] (a : Fin s → ℝ) (ℓ : ℝ) :
    (polytope a ℓ).Nonempty ↔
      (s : ℝ) * ℓ ≤ (∑ i : Fin s, a i) ∧
      ∀ (i : Fin s) (k : ℕ), k < s →
        (k : ℝ) * ℓ ≤ (∑ r ∈ Finset.range (k + 1), a (i - Fin.ofNat s r)) :=
  nonempty_iff a ℓ
```

## Triage

Tier 1, an exact criterion for the question posed in arXiv v1 and the conference version. The delivery uses `admission_basis: escape-witness`. In `leastPoint_mem`, extending a maximizing path by one link proves the successor inequality. A short extension is bounded by the successor maximum, and a full-cycle extension is nonpositive by the cycle bound and bounded by the empty-path term. This feasibility argument was preregistered under “Proof and verification.” [Issue #44341](https://github.com/the-omega-institute/trureturing/issues/44341)

The reverse implication of `nonempty_iff` and the membership component of `isLeast_leastPoint` both use `leastPoint_mem`. The criterion concerns the full polytope, including a singleton cycle. Feasibility of a prescribed total-sum slice is outside the question after Lemma 6.1.

## ASSUMED-UNVERIFIED

Publication priority for the explicit capped cyclic formulas remains unverified. The full journal text and comprehensive forward-citation coverage are the outstanding literature boundaries. [Literature note](../Library/Convexity/kantarcioguzozelravichandran2022chainlink.md)
