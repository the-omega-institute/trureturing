---
slug: fokam-souop-bitjoka-2026-desargues-tight-candidate
bibkey: fokamsouopbitjoka2026deficiency
doi: 10.48550/arXiv.2611.38617
url: https://arxiv.org/abs/2611.38617v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.result
---

# Fokam Souop–Bitjoka Problem 2, tight Desargues candidate

## Problem

> Proposition 5.4 shows that no lower bound on the host degree proves $\eta(P)=16$, $\eta(B)=20$ or $\eta(D)=32$. The spectral argument of Section 6 proves the first and gives $\eta(D)\geq 30$. Find a structural argument that proves $\eta(B)=20$ or $\eta(D)=32$, or that explains $\eta(H)=36$. In particular, can Lemma 6.1, possibly combined with interlacing, exclude the tight candidate pair $(30,6)$ for $D$ (Remark 6.7), and which argument excludes the non-tight degree $d=5$ at order 30?

This dossier treats the tight pair $(30,6)$ subquestion. The host ranges over all finite abelian groups of order thirty with a symmetric, six-element connection set omitting zero. Proposition 4.11 identifies $D$ with the bipartite Kneser graph $H(5,2)$ by complementing the three-element subsets in the middle layers of the five-cube. [Problem 2](https://arxiv.org/html/2611.38617v1#Thmproblem2) · [Proposition 4.11](https://arxiv.org/html/2611.38617v1#S4.Thmtheorem11) · [Library note](../Library/CayleyGrowth/fokamsouopbitjoka2026deficiency.md)

## Motivation

In a putative embedding, the twenty cubic vertices send $20(6-3)=60$ edges to the ten omitted vertices, exhausting their $10\cdot 6=60$ incident edges. Lemma 6.1 uses this equality to make the two parts equitable. Each occupied vertex has three omitted neighbors, and each omitted vertex has all six neighbors in the occupied part. The centered indicator of the omitted set is therefore an adjacency eigenfunction with eigenvalue $-3$. [Lemma 6.1](https://arxiv.org/html/2611.38617v1#S6.Thmtheorem1)

Cayley adjacency is diagonal in the character basis, so this equation restricts the nonzero-frequency Fourier coefficients of the omitted-set indicator to modes with eigenvalue $-3$. The finite-field calculation over $\mathbb{F}_{211}$ sharpens that restriction enough to force the ten omitted vertices to form a coset modulo three, exposing translation symmetry on the two occupied sheets. [Section 6](https://arxiv.org/html/2611.38617v1#S6) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.md)

## Gap

Fokam Souop and Bitjoka give the order exclusion by certified SAT. Zixuan He gives a structural exclusion of $(30,6)$ in Theorem 1, Section 2 of *A hand proof of the tight Desargues obstruction at order 30*, Zenodo v1.0, published December 3, 2026. He restricts the Fourier modes by cyclotomic traces and excludes order-six modes using the Boolean indicator. The resulting coset makes translation by three a part-preserving automorphism of order ten. The faithful action on the five ground points rules out that order in $S_5$. [Theorem 5.1](https://arxiv.org/html/2611.38617v1#S5.Thmtheorem1) · [He, Theorem 1](https://doi.org/10.5281/zenodo.24765786)

## Route

Lemma 6.1 gives an equitable complement at equality in the degree bound. In the cyclic group of order thirty, apply the finite Fourier transform over the field of order 211 to the omitted-vertex indicator. The coefficient at frequency ten is nonzero because the three residue counts sum to ten. Its eigenvalue equation excludes steps divisible by three. The remaining residue calculation forces the indicator to separate along the coordinates modulo three and ten. A nonzero coefficient at ten forces dependence on the coordinate modulo three, and the indicator can vary along only one coordinate. Its ten vertices therefore form one coset.

The two other cosets are the sheets. The relation of having no common occupied neighbor between distinct vertices on one sheet is the Petersen graph. Translations within a coset preserve that relation and force a four-cycle, contradicting the fact that two distinct two-element subsets have at most one common disjoint two-element subset.

## Falsifier

An induced copy of the bipartite Kneser graph in any admissible order-thirty, degree-six abelian Cayley host would contradict the exclusion. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.lean)

## Evidence

The Lean theorem `result` proves that the bipartite double cover of $KG(5,2)$ has no induced embedding into any additive Cayley graph on a finite abelian group of order thirty whose connection set has six elements, omits zero and is closed under negation. The proof uses the equitable complement and finite-field Fourier separation, with kernel-checked finite arithmetic for the residue identities. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.md)

## Triage

The Lean theorem addresses the single pair $(30,6)$ in Problem 2. The host quantifier includes all finite abelian groups of order thirty, without an extra connectedness assumption. Proposition 4.11 identifies the formal graph with the Desargues graph. He also treats the degree-five branch at order thirty and the degree-six branch at order thirty-one. [Proposition 4.11](https://arxiv.org/html/2611.38617v1#S4.Thmtheorem11) · [Problem 2](https://arxiv.org/html/2611.38617v1#Thmproblem2) · [Degree-five dossier](fokam-souop-bitjoka-2026-desargues-degree-five.md) · [He, Theorem 2](https://doi.org/10.5281/zenodo.24765786)

## ASSUMED-UNVERIFIED

Whether a structural proof of this exclusion predates He’s v1.0 is unverified. [He, Theorem 1](https://doi.org/10.5281/zenodo.24765786)
