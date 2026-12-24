---
slug: grinberg-liber-2026-phylogenetic-field-bound
bibkey: grinbergliber2026phylogenetic
doi: 10.48550/arXiv.2612.02365
url: https://arxiv.org/abs/2612.02365v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.result
---

# A field-size bound for concave phylogenetic maximizers

## Problem

Grinberg and Liber, *Positive Greedoids from Concave Phylogenetic Functions*, arXiv:2612.02365v1, §6, Question 6.2, ask

> Is there a bound on the size of the ground field, or at least a meaningful bound on its characteristic, that ensures that $\mathcal{M}_{\phi}$ is a Gaussian elimination greedoid over this field?

Let $T$ be a finite rooted tree and $X$ any subset of its leaves. For an edge $e$ let $X(e)$ be the selected leaves whose root path contains $e$. Let $\Gamma$ be any totally ordered abelian group, and let $\phi_e:\{0,\ldots,|X(e)|\}\to\Gamma$ satisfy $\phi_e(j-1)-\phi_e(j)\le\phi_e(j)-\phi_e(j+1)$ for $1\le j<|X(e)|$. The score is $\Psi_\phi(S)=\sum_e\phi_e(|S\cap X(e)|)$. A maximizing set maximizes this score among all sets of its own cardinality.

For every field $F$ with $|F|\ge2^{|X|}$, the claim is the existence of one square matrix $A$ whose minor on the first $|S|$ rows and the columns labelled by $S$ is nonzero precisely when $S$ maximizes. This includes the empty selected-leaf set and the empty subset. [Primary source, §1](https://arxiv.org/html/2612.02365v1#S1) · [Question 6.2](https://arxiv.org/html/2612.02365v1#S6.Thmtheorem2)

## Motivation

Theorem 1.1 represents the maximizers by a rational matrix with nonnegative stalactic minors. The cited 2024 result has the size bound $|X|$ in the ultrametric perimeter setting. The complete flag from Theorem 1.1 also makes a characteristic-independent path-network proof available. [Grinberg 2024, Theorem 3.1](https://arxiv.org/pdf/2001.05535v5) · [Primary source, §6](https://arxiv.org/html/2612.02365v1#S6)

## Gap

Proposition 4.1 of the primary source uses positivity in the rational coefficient field to keep leading terms from cancelling. Positive integer coefficients can vanish in positive characteristic. A characteristic-independent coefficient argument and a common grid specialization give a uniform bound. The direct Lean argument and an independent deduction from published path-minor results give the same bound.

## Route

### Path-network proof

For $n=|X|>0$, take the complete flag of row prefixes supplied by Grinberg and Liber, Theorem 1.1. Its full determinant is nonzero, and each nonempty proper minor support is determined by the nonnegative Plücker coordinates. Boretsky's Theorems 1.1 and 4.11 place the flag in a totally nonnegative cell. For each $J\subseteq[n]$, its rank-$|J|$ support is the existence of vertex-disjoint paths from $[|J|]'$ to $J$ by Theorem 4.25. The full set is supported, and the empty set uses the empty path family. [Grinberg and Liber, Theorem 1.1](https://arxiv.org/html/2612.02365v1#S1.Thmtheorem1) · [Boretsky, Theorems 1.1, 4.11 and 4.25](https://doi.org/10.5802/alco.511)

Boretsky's Definitions 4.22 and 4.26 attach one variable to each vertical edge and fix the other weights at $\pm 1$. The associated square path matrix sums the weights of all directed paths from each primed source to each labelled sink. Its prefix minors have the signed path-family expansion in Corollary 3.9, equation (5), and Proposition 4.28 identifies this path matrix with the cell matrix. Lemma 4.30 proves that the vertical edges determine the family and that its resulting squarefree monomial has coefficient $+1$. The expansion is over $\mathbb Z$ and hence is valid over every field, including in characteristic two. Unsupported minors are zero polynomials. [Boretsky, Corollary 3.9 and §4.3](https://doi.org/10.5802/alco.511)

The product of the $m$ supported nonempty minor polynomials is nonzero and has degree at most $m$ in each variable. Alon's Lemma 2.1 gives a common nonvanishing evaluation once each variable has $m+1$ available field elements. Since $m\le 2^n-1$, the condition $|F|\ge 2^n$ suffices for all cardinalities at once. The empty minor equals $1$, and $n=0$ uses the empty matrix. This grid bound is a deduction from the cited works. The Lean proof below obtains it by a different construction. [Alon, *Combinatorial Nullstellensatz*, Lemma 2.1](https://doi.org/10.1017/S0963548398003411)

### Checked recursive-minor proof

Choose an order of the children at every internal vertex. Number selected leaves from zero in the resulting depth-first order. Each ordinary leaf gives a Boolean in `Tree.leaf`, and each internal vertex with $d$ children gives a `Tree.node` indexed by `Fin d`, with its original child-edge functions. Each finite-domain function extends to natural counts, for instance by keeping its value at the upper endpoint. The model's monotonicity condition on `Fin` of the child size is equivalent to the adjacent inequalities (1). Both the score and the concavity predicate use only values within the original finite domain.

The dependent block equivalence `finSigmaFinEquiv` enumerates all selected descendant leaves of each node consecutively. The child restriction `childColumns` keeps exactly those local leaf positions whose corresponding parent positions belong to the chosen subset. Recursively summing the child scores and original edge values gives `Tree.score`, the sum over all edges in (2). The compiled identity `Tree.exponent_eq_score_empty_sub_score` gives
$$
E(S)=\Psi_\phi(\varnothing)-\Psi_\phi(S).
$$
This is the normalization in Convention 4.1. Order reversal under subtraction makes $E(S)$ minimal in its cardinality layer exactly when $\Psi_\phi(S)$ is maximal there. A strictly increasing transformation depending on cardinality preserves the comparison within that layer, as in (3)–(4). [Grinberg and Liber, Convention 4.1](https://arxiv.org/html/2612.02365v1#S4.Thmtheo1)

Use group-algebra monomials with exponents in $\Gamma$ and independent variables for the generic mixing matrices. The recursive minor theorem proves vanishing below $E(S)$, a monomial coefficient one at $E(S)$, and multiaffinity of that coefficient polynomial. In Cauchy–Binet, unbalanced child blocks vanish, taking initial rows in each child attains the smallest exponent, and a matching monomial identifies its own intermediate column set and permutation.

Across the $2^{|X|}-1$ nonempty column sets, the product of the leading coefficient polynomials is nonzero and has each individual degree at most $2^{|X|}-1$. The product-grid vanishing theorem yields simultaneous specialization with $2^{|X|}$ choices per variable. The empty minor equals one. The resulting group-algebra matrix maps into the Hahn field with original coefficients in $F$ and exponent group $\Gamma$. Invertibility and valued row elimination yield integral entries and an upper unitriangular submatrix in pivot order. Reordering those columns can change the determinant's sign and preserves its order. A lower triangular left factor shifts the orders of all minors of a fixed row prefix by minus the least exponent in the layer. Reduction to the constant coefficient in $F$ commutes with determinants and detects precisely the zero-order normalized minors. [Grinberg and Liber, §5, equations (52)–(56)](https://arxiv.org/html/2612.02365v1#S5)

## Falsifier

A concave finite rooted tree and a field of cardinality at least $2^{|X|}$ for which no common matrix realizes all maximizing subsets would refute the claim. A disagreement between the literal edge score and the exponent comparison, a vanished leading coefficient on every permitted grid point, or an incorrect residue at any prefix would refute the respective construction step.

## Evidence

The declaration `D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.result` states the common matrix existence directly in terms of comparisons of `Tree.score` for every same-size subset. It applies for arbitrary fields and ordered additive commutative groups, with the cardinal bound expressed through `ENat.card`. The recursive property is `recursiveMinorTheorem` and the normalized root orders and residue test are `exists_normalized_root_minors`, both in the same namespace.

[Model and score](../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel.lean) · [Recursive minor theorem](../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors.lean) · [Representation theorem](../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.lean) · [Bibliography](../Library/LinearAlgebra/grinbergliber2026phylogenetic.md)

## Triage

The explicit sufficient bound answers the general existence question (Question 6.2) in every characteristic. The authors suggest the sharper bound $|F|\ge |X|$ in the paragraph immediately before Question 6.2. Issue #42878 tracks a proposed counterexample to that sharper bound, a fixed instance with 45 selected leaves over the field of 47 elements. For $|X|\ge 2$, it is necessary for a uniform guarantee. On a star with zero edge functions, every singleton and pair maximizes. If $A$ represents these supports, each first-row entry $A_{1j}$ is nonzero and nonzero two-row minors force the ratios $A_{2j}/A_{1j}$ to be pairwise distinct. The strict linking question is covered by the existing Question 6.1 dossier. [Grinberg and Liber, §6](https://arxiv.org/html/2612.02365v1#S6) · [Issue #42780](https://github.com/the-omega-institute/trureturing/issues/42780) · [Issue #42878](https://github.com/the-omega-institute/trureturing/issues/42878)

## ASSUMED-UNVERIFIED

An earlier explicit statement of this bound for the full phylogenetic class remains unverified. The accessible literature and search limits are recorded in the bibliography.
