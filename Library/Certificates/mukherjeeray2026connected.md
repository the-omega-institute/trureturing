---
bibkey: mukherjeeray2026connected
authors: Sanjay Mukherjee; Papi Ray
year: 2026
title: On the connected zero forcing polynomial of finite trees
doi: 10.48550/arXiv.2611.10985
url: https://arxiv.org/abs/2611.10985v1
claim: Problem 5.2 asks for the unicyclic connected zero forcing polynomial and its coefficientwise extrema. Problem 5.3 asks for a fixed ordered low-index <= and high-index >= coefficient crossing for every pair of same-order trees, without a common leaf count.
strata_touched:
  - D5/S3/Combinatorics/Graph/ZeroForcing/ConnectedForcingCrossingRefutation
  - D5/S3/Combinatorics/Graph/ZeroForcing/CrossingSmallestOrder
  - D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial
license: CC-BY-4.0
triage: anchor
---

# Connected zero forcing polynomials of trees

## Verified locator

DOI: 10.48550/arXiv.2611.10985

https://arxiv.org/abs/2611.10985v1 ; primary HTML https://arxiv.org/html/2611.10985v1#S5.Thmtheorem3 ; PDF https://arxiv.org/pdf/2611.10985v1 . Version 1, Section 5, Problem 5.3, PDF page 21. The source HTML identifies the license as CC BY 4.0.

## Problem 5.2

> Determine the connected zero forcing polynomial of a unicyclic graph.

This first sentence concerns all coefficients of the connected zero forcing polynomial for each
individual unicyclic graph. The coefficient of degree k counts initial connected zero forcing
sets of size k. A unicyclic graph is connected and has exactly one undirected simple cycle.
The second sentence asks for coefficientwise extrema at fixed order and number of pendant vertices.
[Version 1, Section 5, Problem 5.2, printed page 21](https://arxiv.org/html/2611.10985v1#S5.Thmtheorem2)

Brimkov and Hicks use the cycle and its attached paths in their minimum connected forcing result.
Brimkov gives the bare-cycle polynomial in Proposition 7.8 of his thesis. Brimkov, Davila and
Schuerger enumerate connected forcing sets of finite trees. The unicyclic formula uses the actual
endpoint omission flags to combine rooted selections along a proper cycle arc.
[Brimkov–Hicks](https://doi.org/10.1016/j.dam.2017.05.016) · [Brimkov's thesis](https://hdl.handle.net/1911/102270) · [Brimkov–Davila–Schuerger](https://arxiv.org/abs/2507.11194)

## Problem 5.3

> Given two trees T₁∈𝔗ₙ,ₚ₁ and T₂∈𝔗ₙ,ₚ₂, can we always find an integer l, with 1≤l≤n, such that Z_C(T₁,i)≤Z_C(T₂,i) for 1≤i≤l and Z_C(T₁,i)≥Z_C(T₂,i) for l+1≤i≤n?

The source family consists of all n-vertex trees with exactly p degree-one vertices. A connected zero forcing set is an ordinary zero forcing set whose initially induced subgraph is connected. Coefficients count vertex subsets of each cardinality. The fixed order and mandatory nonempty low segment are material. No initial swap, leaf-count ordering or global exclusion of paths is stated in the question.

## Source example and boundary

Section 4 already gives the four-vertex path and star, with coefficient lists (0,2,3,2,1) and (0,0,0,3,1). These data and examples are attributed to the authors. The formal refutation needs only the singleton coefficients, derived from the forcing semantics. The source's proved tree results and separate Problem 5.2 are outside this settlement. Authorial intent beyond the printed orientation is unverified.

## Smallest order of a counterexample

CrossingSmallestOrder.result states that all trees of order n have equal coefficients exactly
when n ≤ 3, and that the assertion restricted to trees of a fixed order n holds exactly when
n ≤ 3. All trees on at most three vertices are isomorphic to the path on as
many vertices and so have equal coefficients; at every order n ≥ 4 the path followed by the star
has no cutoff, since the path has two connected forcing sets of size one and the star none.
