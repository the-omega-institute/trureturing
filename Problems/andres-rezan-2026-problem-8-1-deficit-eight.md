---
slug: andres-rezan-2026-problem-8-1-deficit-eight
bibkey: andresrezan2026strictlymatched
doi: 10.48550/arXiv.2611.06703
url: https://arxiv.org/abs/2611.06703v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight
---

# Andres–Režan Problem 8.1 at edge deficit eight

## Problem

Problem 8.1 asks “Determine $C(n,m)$ for further values of $n$ and $m$.” The registered Tier 2 restriction fixes $m+8=\binom n2$ for natural $n,m$. The graph is simple and may be disconnected. It admits an automorphism whose square is the identity, whose moved vertices are adjacent to their images, and whose fixed vertices form a clique. Ordinary graph isomorphism counts each graph class once, regardless of how many such automorphisms it admits. [Paper v1](https://arxiv.org/html/2611.06703v1#S8.Thmtheorem1) · [Preregistration #40608](https://github.com/the-omega-institute/trureturing/issues/40608)

## Motivation

Table 2 gives the seven values for admissible orders through 11. The deficit-eight restriction asks for the remaining finite values and the eventual count. [Table 2](https://arxiv.org/html/2611.06703v1#S5.T2)

## Gap

The preregistration records a search of the versioned paper, Crossref, OpenAlex, OEIS A363771 and A363772, and targeted GitHub issues and pull requests. The search found no exact result for the missing values at this deficit. [Preregistration #40608](https://github.com/the-omega-institute/trureturing/issues/40608)

## Route

Complementation turns strict matching into an involution moving every unordered edge of the complement. Remove isolated vertices to obtain an eight-edge support of order at most 16. Padding the support with fixed isolated vertices and complementing recovers the ordinary isomorphism class of the original graph. The certified catalogue enumerates the 52 usable connected types exactly once. The quantified terminal coverage relation identifies the eligible graph representatives among the insertion candidates. Catalogue validity and exhaustiveness use its two directions, and the uniqueness proof separates ordinary graph isomorphism classes. A type can occur in single copies if it has an involution moving every edge. Otherwise it occurs with even multiplicity. The weighted convolution counts the resulting multisets with total edge weight eight and support order at most $n$. [Lean source](../D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.lean)

## Falsifier

A missing usable connected type, duplicate ordinary isomorphism classes among the catalogue indices, or a mismatch against any Table 2 value would invalidate the count derived from the catalogue.

## Evidence

The constraint $m+8=\binom n2$ gives $n\ge5$ and $m=\binom n2-8$. The counts at orders 5 through 15 are $1,5,14,28,45,58,67,73,76,77,78$. For every order $n\ge16$ the count is $79$. In particular $C(11,47)=67$, $C(12,58)=73$, $C(15,97)=78$, and $C(16,112)=79$. [Exact count theorem](../D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.lean)

## Triage

`AndresRezan.ConnectedCensus.paper_deficit_eight` proves the count for the registered deficit-eight restriction of Problem 8.1.

### What the settlement shows

The support bound of sixteen makes the weighted convolution sufficient for all admissible orders. The bound is attained by the count: order fifteen has 78 classes and the count is 79 exactly from order sixteen onward. Thus the seven Table 2 entries at this deficit extend to four new finite entries at orders 12 through 15 and the entire infinite plateau. These conclusions are proved by `D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight`. Other edge deficits in Problem 8.1 remain outside this settlement.

## ASSUMED-UNVERIFIED

The literature search was bounded. [Search scope](https://github.com/the-omega-institute/trureturing/issues/40608)
