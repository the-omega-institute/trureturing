---
slug: iga-klivans-kostiuk-yuen-adinkra-smith-conjecture-three
bibkey: igaklivanskostiukyuen2022adinkras
doi: 10.48550/arXiv.2202.02821
url: https://arxiv.org/abs/2202.02821v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.result
---

# The Adinkra Polynomial Smith Form Conjecture

## Problem

Conjecture 3 of Iga, Klivans, Kostiuk and Yuen, arXiv:2202.02821v1, printed p. 33, asks whether the polynomial Laplacian has Smith form over the integer polynomial ring whenever the integral Laplacian has factors 1 and N(N−1), each with multiplicity |V|/2. Its conclusion specifies factors 1 and 2(N−1)x+(N−1)(N−2), each with multiplicity |V|/2.

The proposition ranges over the finite nonempty Adinkras of Definition 3 with N positive and their vertex orders. The source uses color 1 for the indeterminate. Relabel the colors in the order 2 through N followed by 1, leaving the distinguished color at the last index. Every choice of distinguished color can occur under such a relabeling. The counterexample uses the matching between the prism layers.

## Motivation

A Smith diagonal over the integer polynomial ring would provide compatible invariant factors after integral and finite-field specialization. A single exact prism tests the asserted sufficiency of the integral factors.

## Gap

Issue #37376 records a bounded literature screen of the original paper, Yuen's 2024 follow-up and the 2025 erratum. That screen leaves the sufficiency question in scope and does not settle priority outside the checked sources.

## Route

Start with the paper's signed four-color complete bipartite graph and connect two layers by the fifth matching, negating horizontal signs in the second layer. The alternating bicolor walk closes with four distinct vertices and exactly one or three dashed edges. The prism is connected.

The integer Laplacian has diagonal blocks 5I−A and 5I+A and matching blocks −I. Integer block operations produce diag(I₈,20I₈) with unit determinants and a divisibility chain. The polynomial lift replaces 5 by x+4 and the matching blocks by −xI. Its determinant is (8x+12)⁸. Over the field of two elements, x=0 deletes the matching and gives rank 4. At x=1 the integer certificate reduces to rank 8.

Under a Smith form, the first factor that vanishes at x=0 and survives at x=1 must have positive degree. Divisibility forces at least twelve positive-degree factors, whereas the determinant degree is eight.

## Falsifier

A failure of the graph law, a mismatch with the weighting or integer premise, or an error in either specialization rank or the determinant would invalidate the mathematical refutation. A prior published settlement would affect open-problem admission and priority.

## Evidence

The theorem `D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.result` proves the literal negation of `claim`. The argument rules out every polynomial Smith form for the example. The general obstruction is `D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction.not_hasSmithNormalForm_of_evalTwo_rank_drop`.

## Triage

Tier 1 named external conjecture with provenance recorded in issue #37376. The signed prism already appears as Example 6. The obstruction comes from comparing its two specialization ranks with the degree allowed by the Smith divisibility chain.

### What the settlement shows

- Proved by `D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction.not_hasSmithNormalForm_of_evalTwo_rank_drop`. For any square polynomial matrix with nonzero determinant and a Smith form, a specialization rank increase requires that the lower rank be at least the size minus the determinant degree.
- Proved by `D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.result`. Even the integral factors 1 and 20 with equal multiplicities do not suffice. The proof refutes the existence clause and therefore also refutes the specified-factor statement.
- Proposition 49 concerns a minimum over polynomial lifts and only requires a lift whose determinant has the prescribed multiplicity. Its construction starts from an integral Smith form and remains available independently of the failed assertion about this colored lift.
- Open here. Classify which distinguished colors and which Adinkras with the stated integral factors admit a Smith form over the integer polynomial ring.

## ASSUMED-UNVERIFIED

The bounded literature screen leaves priority unresolved. The source correspondence includes the printed Definition 3 domain and the color relabeling above.
