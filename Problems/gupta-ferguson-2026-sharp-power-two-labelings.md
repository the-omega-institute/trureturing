---
slug: gupta-ferguson-2026-sharp-power-two-labelings
bibkey: guptaferguson2026additiveenergy
doi: 10.48550/arXiv.2610.31807
url: https://arxiv.org/abs/2610.31807v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeComplexityWeakProductRefutation.result
---

# Sharp cyclic labelings at powers of two

## Problem

Gupta, Ferguson, A. Iosevich, J. Iosevich, Tian and Song ask in Question 12.1 of *Additive energy and Fourier complexity of graphs*:

> Can the Boolean constraints in the normal form of Section 4 be replaced by a structural description of all sharp graphs? In particular, what is the classification at powers of two and at orders with several distinct prime divisors?

This branch concerns every cyclic labeling of a simple graph of order $2^r$ for $r\ge 1$ with at least one edge. [Question 12.1](https://arxiv.org/html/2610.31807v1#S12.Thmtheorem1)

## Motivation

The fixed-label Fourier criterion and the directed-edge energy equality describe the same labelings. The power-of-two restriction permits an explicit description in terms of step sets on each vertex parity and a test at each half-frequency.

## Gap

The source treats odd prime powers and gives constraints on the Fourier involution. The preregistered literature screen checked the source, its precursor and the multipartite follow-up for the power-of-two classification. [Preregistration #43491](https://github.com/the-omega-institute/trureturing/issues/43491)

## Route

Unit equivariance gives the two possible signs after reduction modulo half the order. When the reduction changes, each diagonal-frequency fiber contains two points. The zero diagonal cancels their same-parity contribution. In the cross block the difference and sum coordinates run through all pairs of equal parity. On each such parity the Boolean condition makes one kernel sufficient. The two full frequencies above each half-frequency yield the stated scalar tests.

## Falsifier

A sharp cyclic labeling outside the step-set family, a member of the family passing the scalar tests with strictly smaller additive energy than the spectral bound, or a discrepancy in the directed-edge energy normalization would contradict the classification.

## Evidence

The defining comparison is the sum of squared directed-edge pair counts against $N^2\operatorname{tr}(A^4)$. For two labels the graph with an edge is $K_2$. Higher orders allow either same-parity step set to be empty and permit zero Fourier columns.

## Triage

Classification theorem for the power-of-two branch of the published question. [Preregistration #43491](https://github.com/the-omega-institute/trureturing/issues/43491)

## ASSUMED-UNVERIFIED

The branch for orders with several distinct prime divisors lies outside the power-of-two claim. The cited literature screen gives the scope of the prior-art evidence.
