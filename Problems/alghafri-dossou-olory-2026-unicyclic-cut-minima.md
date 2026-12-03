---
slug: alghafri-dossou-olory-2026-unicyclic-cut-minima
bibkey: alghafridossouolory2026connectedsets
doi: 10.48550/arXiv.2612.00029
url: https://arxiv.org/abs/2612.00029v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum.result
---

# Unicyclic minimizers at fixed order and cut count

## Problem

Section 8.4(4) of Alghafri and Dossou-Olory, arXiv:2612.00029v1, lists the following fixed-cut minimization problem.

> Unicyclic graphs [10, Problem 4.1] for 5 ≤ c ≤ n − 5, and for c = n − 3.

At each order n and cut count c, determine the least number of nonempty vertex sets inducing a connected subgraph and characterize every minimizing finite simple unicyclic graph up to isomorphism. [Versioned source](https://arxiv.org/pdf/2612.00029v1#page=39)

## Motivation

The fixed-cut condition can force a different extremal graph from the unconstrained unicyclic minimum. Counting only induced connected graphs is material.

## Gap

The source gives low-cut and deficit-four cases. The listed deficit-three case follows from Dossou-Olory’s Theorem 9, whose unique unconstrained minimizer is feasible at c = n − 3. The middle interval asks for all ties at each pair, with no upper bound on the order. [Library locator](../Library/Combinatorics/alghafridossouolory2026connectedsets.md) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/39189)

## Route

Bridge reattachments preserve order, edge count and cut count while strictly improving the connected-set count in the forbidden configurations. Consequently the off-cycle cut vertices at each cycle root form a path, with leaf bundles at its ends. Strict concavity under transfers between two positive path lengths forces all off-cycle cut length into a single path. Enumerating cycle sizes and feasible leaf multiplicities gives a finite score list. The candidate score counts by the connected support on the cycle and by connected sets lying wholly in an attachment.

## Falsifier

A feasible graph below the computed bound, or an equality graph outside the isomorphism classes represented by the minimizing codes, would refute the characterization.

## Evidence

The global bound and equality characterization are stated by GlobalMinimum.result, with feasibility and attainment in the same module. The parameters range over every n and c with n ≥ c + 3. With zero cuts a cycle gives count n(n − 1) + 1. With positive cuts the computed list retains all tied codes, allowing repeated representations of a graph. [Lean source](../D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum.lean)

## Triage

For five non-cut vertices and c ≥ 5 the minimum is c choose 2 plus 10c + 26. Its unique isomorphism class is the square with a path of c − 1 edges to a vertex bearing two leaves. The triangle-tadpole formula and uniqueness for c = n − 3 are literature-attested. [Theorem 9](https://arxiv.org/pdf/1812.02422v2#page=7)

## ASSUMED-UNVERIFIED

Worldwide publication priority is unverified.
