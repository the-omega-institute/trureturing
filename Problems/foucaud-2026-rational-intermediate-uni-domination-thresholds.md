---
slug: foucaud-2026-rational-intermediate-uni-domination-thresholds
bibkey: foucaudetal2026unidomination
doi: null
url: https://arxiv.org/abs/2611.21210v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/JeanSeoCubicErrorDetectingCode
---

# Rational intermediate thresholds for non-overlapping uni-domination

## Problem

Foucaud, Gerard, Laforest and Pham write in §5, p. 12 of arXiv:2611.21210v1, “the complexity of the intermediate thresholds $c\sqrt n$ with $1<c<4$ is unknown.” The registered question asks about the weak inequality $F(G)\ge c\sqrt{|V(G)|}$ for each fixed rational $c$ in this interval on explicitly encoded finite simple undirected graphs. Here $F(G)=ud^*_+(G)$ is the maximum of the sum of closed-neighborhood sizes over sets with disjoint closed neighborhoods. [Version 1](https://arxiv.org/pdf/2611.21210v1#page=12) · [Registration #45946](https://github.com/the-omega-institute/trureturing/issues/45946)

## Motivation

Closed neighborhoods also underlie error-detecting identifying codes, where the problem requires domination and separation. The non-overlapping objective instead asks how many vertices disjoint closed neighborhoods can cover. The paper's sharp lower bound $1+\sqrt{n-1}$ for positive order and its NP-completeness theorem at $4\sqrt n$ give the two ends of the question. [Closed-neighborhood code formulation](../D5/S3/Combinatorics/Graph/Domination/JeanSeoCubicErrorDetectingCode.lean) · [Theorem 9](https://arxiv.org/pdf/2611.21210v1#page=11)

## Gap

The registered result is NP-completeness for every pair $a,d\in\mathbb{N}$ with $d>0$ and $1<a/d<4$, taking the quotient in $\mathbb Q$. Each pair fixes a decision language. A word for order $n$ has $n$ one bits followed by a zero and exactly $n^2$ row-major adjacency bits, symmetric with zero diagonal. The language accepts a valid word exactly when the associated graph on $\mathrm{Fin}(n)$ satisfies the weak comparison. It rejects invalid words. The single zero encodes order zero. This scope leaves strict comparisons, intermediate thresholds on restricted graph classes, succinct input, arbitrary real constants and a threshold supplied as part of the input as separate problems.

## Route

The machine reduction starts from signed 3-SAT, passes through positive exact-one and regular exact cover by triples, then emits the weak-threshold-at-four graph words. For large regular exact cover instances it implements the split construction of Theorem 9. Small valid instances have bounded size and are decided directly.

Let $m$ be the source order and $k=\lceil 4\sqrt m\rceil$. Choose the least prime $q>\max(16,d(k+2))$. A normalized projective polarity graph has order $q^2+q+1$ and packing value $q+2$. Adjoin it and then the least number $t$ of isolated vertices at which $k+q+2+t\ge (a/d)\sqrt{m+q^2+q+1+t}$. The crossing occurs for $1\le t\le 8q$. At the first crossing the new ceiling is exactly $k+q+2+t$, and the packing value increases by exactly $q+2+t$. Thus the output is positive exactly when the source word is positive.

For membership in NP, a certificate has one bit per vertex. The verifier checks the graph encoding and packing disjointness. For integer weight $r$ it tests $a^2 n\le d^2 r^2$. The certificate and machine time have polynomial bounds in input length for the fixed rational. [Exact-cover gadgets](../Library/Combinatorics/dockeretal2026exactcover.md) · [Polarity graph](../Library/Combinatorics/goddardetal2000redundance.md)

## Falsifier

A failed transfer would exhibit a valid source word and admissible pair for which the shifted integer cutoff or packing value fails to preserve one direction of membership, or an invalid source word sent to a positive target word. The machine claims additionally require exact emitted words and polynomial time on both accepted and rejected inputs.

## Evidence

The registered endpoint composes unconditional hardness at four with the encoded padding reduction and the target verifier. The separate exact check at four has the general adjacency-word language as its target. Theorem 9 also proves the split-graph result, and its large yes constructions attain equality at $4p$ on order $p^2$. That construction gives no strict-threshold hardness at four. At $c=1$, all valid words satisfy the weak comparison, including the order-zero graph. [Lean endpoint](../D5/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold.lean) · [Source note](../Library/Combinatorics/foucaudetal2026unidomination.md)

## Triage

Tier 1, the registered rational subcase of the published intermediate-threshold question. The preregistration records a bounded search for the padding transfer, with the existing polarity valuation and Theorem 9 as inputs. [Registration #45946](https://github.com/the-omega-institute/trureturing/issues/45946)

### What the settlement shows

The first weak crossing controls the integer ceiling exactly. Additivity of the packing value then preserves both decision outcomes. This gives the same complexity as at four throughout the registered rational interval on explicit general graphs. Theorem 9 remains the source for hardness at four, including its separate split-graph result. At one the weak graph decision is always positive, since $\sqrt n \le 1+\sqrt{n-1}$ for $n\ge1$ and the order-zero graph has value zero. The source question for other fixed constants and the analogous restricted-class and strict-threshold questions retain their own hypotheses.

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded preregistration search remains unverified. Its cited forward-citation check covered nine Semantic Scholar records for the 2000 paper. [Prior polarity construction](../Library/Combinatorics/goddardetal2000redundance.md)
