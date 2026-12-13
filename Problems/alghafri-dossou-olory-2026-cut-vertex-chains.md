---
slug: alghafri-dossou-olory-2026-cut-vertex-chains
bibkey: alghafridossouolory2026connectedsets
doi: 10.48550/arXiv.2612.00029
url: https://arxiv.org/abs/2612.00029v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum.result
---

# Connected induced sets at fixed order and cut count

## Problem

For each $n \ge 3$ and $1 \le c \le n-2$, let $\mathcal H(n,c)$ consist of all finite simple connected graphs of order $n$ with $c$ cut vertices. Let $N(G)$ count the nonempty vertex sets inducing a connected subgraph. Conjecture 1 asks whether $\min_{G\in\mathcal H(n,c)}N(G)=M(n,c)$, with equality precisely for graphs isomorphic to chains $\operatorname{Ch}(a,c,b)$ of score $M(n,c)$. Here $2\le a\le b$, $a+b=n-c+2$, and $M(n,c)$ is the least score over these chains. The endpoint gadgets of orders $a$ and $b$ are edges at order two, two pendant edges at order three, and cycles at all greater orders. They attach at the ends of a path on $c$ vertices. The attachment vertices coincide when $c=1$. [Version 1, §1.2 and Eq. (1)](https://arxiv.org/html/2612.00029v1#Thmtheorem1)

## Motivation

Fixing the number of cut vertices preserves a global constraint while allowing arbitrary numbers of edges and cycles. Exact classification must account for every graph at the least score. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/43894)

## Gap

Theorem 2 proves the conjecture for $c\le 4$ or $c\ge n-4$. The remaining parameter region requires an unrestricted argument controlling both the minimum and all equality graphs beyond finite census ranges. [Version 1, Theorem 2](https://arxiv.org/html/2612.00029v1#Thmtheorem2)

## Route

An admissible chain makes the feasible score set nonempty. Minimize the natural score and analyze any graph at that minimum. The incidence tree of induced blocks expresses the rooted counts at its cut vertices. For one cut, the rooted-block comparison gives the exact equality structure. For two cuts, compare the two flowers and the middle block to the least chain score. For three or more cuts, strict replacements rule out the deepest obstructing cut or inner block while preserving order and cut count. The surviving core projects to the path on actual cut vertices. The endpoint cover and rooted flower equality identify the two gadgets. The chain score set is contained in the unrestricted score set, and every unrestricted minimizer maps back to an attaining chain.

## Falsifier

A feasible graph of score strictly below $M(n,c)$, or a graph of equal score outside the listed isomorphism classes, would refute the respective clause.

## Evidence

The intended resolution declaration is `D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1.conjecture_one`. Its two least-element statements assert attainment and a lower bound for both score sets. Its equality biconditional uses the literal chain with masses $p=a-1$, $q=b-1$ and path length $c-1$. In the chain score calculation the triangular terms are $\binom{p+1}{2}$ and $\binom{q+1}{2}$. The two order-three penalties and the path contribution $\binom{c-1}{2}+2c-1$ match Eq. (1). [Lean source](../D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1.lean) · [Library locator](../Library/Combinatorics/alghafridossouolory2026connectedsets.md)

## Triage

### What the settlement shows

The theorem yields a sharp unrestricted bound and the entire set of attaining isomorphism classes for every admissible pair $(n,c)$. Strict improvements of the actual induced graph force the endpoint structure, and comparison within the chain family keeps every tied pair. In the range of Theorem 2 the general result recovers its minimum and attaining-chain criterion. A further analysis of the two-parameter chain scores yields the explicit values and uniqueness claimed there.

## ASSUMED-UNVERIFIED

Worldwide publication priority is unverified.
