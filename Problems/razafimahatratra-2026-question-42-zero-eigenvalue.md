---
slug: razafimahatratra-2026-question-42-zero-eigenvalue
bibkey: razafimahatratra2026nondiagonalizable
doi: 10.48550/arXiv.2612.10138
url: https://arxiv.org/abs/2612.10138v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.result
---

# Razafimahatratra Question 4.2, zero eigenvalue

## Problem

The first clause of Question 4.2 asks:

> Provided that Γ_q is non-diagonalizable, is 0 an eigenvalue of Γ_q?

The Section 2 graph uses $G_q=\operatorname{PSL}_2(\mathbb F_q)$ for an odd
prime power $q$. For the projective class $h$ of the matrix with rows
$(1,1)$ and $(0,1)$, the three connection families are
$(x,x^{-1})$, $(x,x^2)$, and $(x^{-2},x^{-1})$ with $x$ conjugate to $h$.
Their union defines $C_q$, and $u\to v$ means $vu^{-1}\in C_q$.
[Question 4.2](https://arxiv.org/html/2612.10138v1#S4.Thmthm2) · [Section 2](https://arxiv.org/html/2612.10138v1#S2)

### Statement echo

| Source object or clause | Lean counterpart |
| --- | --- |
| Odd prime power and its finite field | $q=\lvert F\rvert$ for `(F : Type*) [Field F] [Finite F]` and `Odd (ringChar F)` |
| $G_q=\operatorname{PSL}_2(F)$ and its Cartesian square | Mathlib's central quotient `PSL(2, F)` and the product type |
| The projective unipotent $h$ | `upper F 1`, the class of the determinant-one matrix `upperSL F 1` |
| Orbit union $C_q$ | `generators F`, using the three alternatives in `connection` and ordinary set membership |
| Directed adjacency | `arc C u v` means `v * u⁻¹ ∈ C`. The matrix has a 1 at this entry and 0 otherwise |
| Zero eigenvalue | A nonzero complex function `f` on the vertex type with `(adjacencyMatrix (generators F)).mulVec f = 0` |
| Conditional premise | The conclusion holds unconditionally on diagonalizability for the stated finite fields |

## Motivation

The Tier 1 preregistration names the first clause and specifies the stronger
unconditional singularity target. The canonical literature note records the
published graph definition and question.
[#43332](https://github.com/the-omega-institute/trureturing/issues/43332) · [Literature note](../Library/CayleyGrowth/razafimahatratra2026nondiagonalizable.md)

## Gap

Computational Lemma 3.1 and Table 1 treat a finite window. The literature screen
in the preregistration found no general resolution within its stated scope.

## Route

Double transitivity on the projective line and simultaneous conjugation
invariance force the first-coordinate permutation sum to have one diagonal
value and one off-diagonal value. The first component of every connection is a
conjugate of a transvection with parameter $1$ or $-2$. Each has exactly one
fixed point. Thus the trace and the common row sum both equal $|C_q|$, so the
two entry values coincide. The difference of two point indicators pulls back
along the first-coordinate orbit map to a nonzero kernel vector. The change of
variables $v=cu$ identifies the outgoing sum with matrix multiplication.

## Falsifier

A finite field of odd characteristic whose exact Section 2 adjacency matrix
has trivial complex kernel would falsify the stronger theorem.

## Evidence

`D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42.result`
settles the first clause, using the open-problem-resolution admission route.
Its proof uses `FixedPointKernel.cayleyKernel_of_uniqueFixedPoint`, with
`proof_shape: content` for both the general theorem and the source endpoint.
The Scribe marks the endpoint as `Proved`.
[Independent settlement](https://github.com/the-omega-institute/trureturing/issues/43332#issuecomment-7621412198)

## Triage

- Proved. The first-coordinate action gives a zero eigenvalue for both odd
  residue classes of $q$ modulo four, regardless of diagonalizability.
- Proved. In characteristic three the three families coincide as sets, since
  $x^3=1$ implies $x^2=x^{-1}$ and $x^{-2}=x$.
- Open. The detection and rank-difference clauses of Question 4.2 concern
  additional structure beyond the existence of a nonzero kernel vector.

## ASSUMED-UNVERIFIED

The bounded literature search does not certify that no later paper, unpublished manuscript, or independent computation resolves the remaining detection and rank-difference clauses. The source priority and exhaustive absence of duplicates remain unverified.
