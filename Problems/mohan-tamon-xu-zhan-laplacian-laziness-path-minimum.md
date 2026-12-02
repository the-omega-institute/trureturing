---
slug: mohan-tamon-xu-zhan-laplacian-laziness-path-minimum
bibkey: mohan2026laziness
doi: 10.48550/arXiv.2608.20739
url: https://arxiv.org/abs/2608.20739v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Dynamics/LaplacianLazinessPathMinimumRefutation.result
---

# The path minimum for Laplacian laziness

## Problem

For every positive \(n\) and every simple unweighted graph \(G\) of
order \(n\), is the Laplacian laziness of \(P_n\) at most that of
\(G\)? The assertion includes disconnected graphs. Laziness uses
\(L=D-A\) and is the sum of squared diagonal entries of the full
orthogonal projectors indexed by the distinct eigenvalues. [Mohan,
Tamon, Xu and Zhan, Section 8(ii), PDF p. 46](https://arxiv.org/pdf/2608.20739v1#page=46)

## Motivation

The comparison tests whether the path minimizes the unnormalized sum
of long-time average return probabilities at fixed order.

## Gap

The path trace formulas and data through order nine do not establish
a universal lower bound. The order-ten probe used floating-point
ranking followed by exact near-extremal rechecks and reported ties. [Issue #13090
and the order-ten probe](https://github.com/the-omega-institute/trureturing/issues/13090#issuecomment-5983312830)

## Route

An integer polynomial on pairs of eigenvalues gives the same nonzero
scale at equal eigenvalues and zero at unequal eigenvalues when both
are roots of a matrix annihilator. Contracting its coefficient matrix
against the diagonal Laplacian powers then computes the scaled trace,
including the cross terms within repeated eigenspaces.

## Falsifier

The order-sixteen witness is \(\overline{P_8}\square K_2\).
Use labels \(2i+a\), where \(0\le i<8\) and \(a\in\{0,1\}\). Vertices in
the same layer are joined precisely when their base positions differ
by at least two. Between layers, edges join matching base positions.
The witness has laziness \(11/8\), and the same-order path has
laziness \(23/16\).

## Evidence

Godsil's path formula also appears in Coutinho and Godsil, Theorem
15.9.1. Mohan et al. give the path matrix and trace in Theorems
2.8–2.9, the complement trace relation in Lemma 2.5, and the Cartesian
product bound in Theorem 2.3, credited to Godsil, Guo and Sobchuk.
GPT Pro supplied the complement-path construction and the dyadic
spectral separation argument. The fixed-order integer certificate
uses both actual graph Laplacians and in particular independently
reproduces the path trace. [Path formula](https://www.math.uwaterloo.ca/~cgodsil/quagmire/QuantumWalks/pdfs/GrfSpc3.pdf#page=295)
· [Research issue #13090](https://github.com/the-omega-institute/trureturing/issues/13090)

## Triage

The gap \(23/16-11/8=1/16\) supplies a strict witness to the negation of
the entire universal assertion in Section 8(ii). The ordinary family
argument gives witnesses of orders \(2m\) for \(m=2^r\), \(r\ge3\).

## ASSUMED-UNVERIFIED

The least counterexample order and the true minimizers are undetermined here.
