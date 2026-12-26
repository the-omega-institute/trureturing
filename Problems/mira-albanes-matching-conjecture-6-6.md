---
slug: mira-albanes-matching-conjecture-6-6
bibkey: miraalbanes2026matchingmatrices
doi: 10.48550/arXiv.2612.29742
url: https://arxiv.org/abs/2612.29742v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/RealRootedCoefficientNewton
---

# Mira–Albanés Conjecture 6.6

## Problem

> For every graph G, the polynomial Ā(G; x, −1) has only real roots.

The graphs are finite and simple. For a graph with n vertices, the average gives weight 1/n! to each bijective labelling. In equation (13), the diagonal is x, and an edge contributes i above the diagonal and −i below it in label order. Every other entry is zero. This is the specialization s = i and w₂ = −1. [Versioned preprint, §§2, 4 and 6](https://arxiv.org/pdf/2612.29742v1)

## Motivation

The repository’s Newton coefficient inequality derives a coefficient constraint from a real-root hypothesis. In this problem the real-root hypothesis itself is the unknown, and the uniform distribution on total orders couples the edge signs. The paper’s 4-cycle average illustrates the surviving cycle contribution. [Preregistration #46279](https://github.com/the-omega-institute/trureturing/issues/46279)

## Gap

The Hermitian matrix for one labelling gives a real-rooted determinant. A proof for the average needs a stability argument that respects the shared labels. The all-map approximation also needs justification that tied labels have vanishing influence on the evaluations.

## Route

Use a Hermitian sign matrix on vertices paired with labels. Extract a grouped diagonal coefficient that leaves one matrix index per vertex. The extracted coefficient sums the determinants over all vertex-to-label maps. Prove its upper-half-plane nonvanishing by taking one-variable derivatives of the partially extracted polynomial at a shifted point, with the leading coefficients identified by principal minors. Conjugation gives the other half-plane. Collapse distinct assignments to their increasing ranks and bound the fraction of assignments with a collision. The resulting pointwise limit preserves the fixed-degree norm bound for monic real-rooted polynomials.

## Falsifier

A mismatch in the sign, factorial normalization, or label-coordinate determinant in equation (13) invalidates the correspondence. An upper-half-plane zero of a positive-label approximant would invalidate the finite stability step. A nonreal zero of the exact bijective average would refute the conjecture.

## Evidence

`MiraAlbanesMatching.result` proves the all-graph assertion. `MatchingLabelLimit.tendsto_paperMatrix_average` gives the convergence at each complex evaluation point. On the empty vertex type, the unique bijective labelling gives the empty determinant one and the normalizing factorial is one. The same quantified root theorem applies to graph disjoint sums.

## Triage

### What the settlement shows

- **Proved.** Grouped diagonal extraction turns the Hermitian determinant into an average over maps to a finite label set. Dividing the extracted sum by the number of label maps, \(m^{|V|}\), gives a monic real-rooted polynomial for every positive label count \(m\). These conclusions cover all finite simple graphs, including disconnected graphs and the empty graph. `D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant.grouped_diag_coeff` and `D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial.allMapPoly_real_rooted`.
- **Proved.** Ranking distinct labels and bounding collisions gives convergence at each fixed complex point. The fixed-degree norm bound passes to the limit and rules out nonreal zeros of the bijective-labelling average. `D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit.tendsto_paperMatrix_average` and `D5/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching.result`.
- **Open.** Remark 6.7 asks whether a single canonical edge-supported skew matrix represents the average. The proof establishes Conjecture 6.6 directly and leaves that representation question open. [Remark 6.7](https://arxiv.org/pdf/2612.29742v1#page=24)

## ASSUMED-UNVERIFIED

The checked limit is convergence of evaluations at every complex input. Coefficientwise convergence remains an unverified strengthening in this package. The literature comparison supports the stated source interpretation and has bounded coverage.
