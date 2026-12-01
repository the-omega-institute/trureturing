---
slug: nikiforov-2015-rank-six-sign-matrices
bibkey: nikiforov2015extrema
doi: null
url: https://arxiv.org/abs/1502.00359v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Schatten/NikiforovS6/Refutation.result
---

# Nikiforov’s rank-six symmetric sign matrices

## Problem

Vladimir Nikiforov asks whether $S_6$ is empty in Question 2.20 of *Extrema of graph eigenvalues*, arXiv:1502.00359v1, and again in Question 3.12 of *Beyond graph energy: norms of graphs and matrices*, arXiv:1510.02850v2. The class consists of real symmetric matrices of arbitrary finite order with entries in $\{-1,1\}$ and exactly six nonzero singular values, all equal. The singular values are the square roots of the eigenvalues of $A^{\mathsf T}A$, counted with multiplicity. [Question 2.20](https://arxiv.org/pdf/1502.00359v1) · [Question 3.12](https://arxiv.org/pdf/1510.02850v2) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/36049)

## Motivation

These are the equality matrices for the corresponding Ky Fan bound on symmetric sign matrices. At order $n$, the Frobenius norm forces the common nonzero singular value to be $n/\sqrt{6}$. The question asks whether any order admits such an equality matrix.

## Gap

The equal-singular-value condition determines the spectrum but does not by itself forbid a sign matrix. The proof must exclude all normalized row-type distributions at arbitrary order.

## Route

The trace is integral and $\sqrt{6}$ is irrational, so three eigenvalues are positive and three are negative. Choose a positive diagonal entry and normalize its row by simultaneous sign changes on rows and columns. An invertible principal block $B$ of order six containing that index gives the reconstruction $A=UB^{-1}U^{\mathsf T}$. The normalized row types of $U$ lie in $\{1\}\times\{-1,1\}^5$. Each type has frequency at most $1/6$, and each diagonal sign has total frequency $1/2$.

Let $C$ be the weighted Gram matrix of the row types. The spectral bounds on the original matrix restrict to the principal core and show that both $C+(408/1000)B$ and $C-(408/1000)B$ are positive semidefinite. Integer quadratic witnesses combine these inequalities with the frequency bound. When one sign class has fewer than three types, its total frequency is already too small. Otherwise the sum of the three largest coefficients in each sign class bounds the quadratic test, and a strict integer separation gives a contradiction. Orbit coverage checks all 32,768 normalized cores. The 169 eligible representatives give 2,827 maximal compatible extensions, of which 10 have deficient sign classes and 2,817 have integer separation witnesses.

## Falsifier

A real symmetric sign matrix of any order with exactly six equal nonzero singular values would refute the nonexistence theorem. A missing core orbit, a compatible row-type set outside the checked maximal extensions, or a non-strict separator would invalidate the exhaustive argument.

## Evidence

The Lean declaration `SpectralReduction.claim` states existence of such a matrix. `Refutation.result` proves its negation for arbitrary finite order. The finite checker verifies core coverage, extension coverage and the witnesses in the same proof. [Existence claim](../D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction.lean) · [Nonexistence theorem](../D5/S3/Quantum/Schatten/NikiforovS6/Refutation.lean)

## Triage

The rank-six class is empty. The conclusion applies to all orders and both diagonal signs.

## ASSUMED-UNVERIFIED

Global literature priority outside the searches recorded in the preregistration remains unverified.
