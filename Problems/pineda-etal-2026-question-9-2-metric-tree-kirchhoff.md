---
slug: pineda-etal-2026-question-9-2-metric-tree-kirchhoff
bibkey: pinedaetal2026spinalfiedler
doi: 10.48550/arXiv.2612.02764
url: https://arxiv.org/html/2612.02764v1#S9.Thmtheorem2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92
---

# Pineda et al. Question 9.2 on metric-tree Kirchhoff extrema

## Problem

Pineda Montoya, Gallego González, Porras Barrera and Rúa Muñoz,
*When the branches fit inside the diameter: extremal entries of Fiedler
vectors on trees*, arXiv:2612.02764v1, §9, p. 17, ask:

> Let Γ be a compact metric tree in which some diametral path contains
> every vertex of degree at least three. Are the global extrema of every
> eigenfunction of the first nonzero Kirchhoff eigenvalue at distance
> diam(Γ) from each other?

[Question 9.2](https://arxiv.org/html/2612.02764v1#S9.Thmtheorem2)

## Motivation

The metric-tree analogue replaces discrete vertex modes with edgewise
differential equations, continuity of values and Kirchhoff derivative
conditions. [Preregistration #42339](https://github.com/the-omega-institute/trureturing/issues/42339)
specifies the finite compact real metric tree with at least one edge of
positive length, including every nonzero real first-positive eigenfunction
and every opposite extremum pair.

## Gap

The preregistration identifies leaf-extremum results, general-tree
counterexamples and the star case, and records no proof for the full
diametral-spine condition in the searched literature. Kennedy and Rohleder,
arXiv:2003.14335v4, Proposition 4.12, prove the result for stars. The
bounded search and its forward-citation limitation are documented in
the preregistration. Global literature completeness remains unverified.

## Route

Take a finite simple tree with positive unoriented edge lengths. Its
realization glues the endpoints of closed real intervals at their
vertices. The distance is the minimum length of finite chains of
edge segments, including points in edge interiors. The diametral
spine is an isometry from [0,D], where D > 0, whose range contains
all degree-at-least-three vertices and for which all distances are
at most D. The proof extracts the corresponding graph walk and
the finite ordered list of occupied attachment coordinates. Every
off-spine component is a pendant path of length ℓ ≤ min(x,D−x) at
coordinate x. The coordinate map is surjective and preserves
distances. Equal-length pendants keep distinct component indices.

The real carrier is the product of Lebesgue L² spaces on the
unoriented edge intervals. Its Kirchhoff domain uses absolutely
continuous representatives of the value and first derivative on
each interval, a square-integrable second derivative, agreement
of vertex values and zero sum of outward first derivatives at each
vertex, including Neumann leaves. The negative second derivative
is independent of the domain representative. The eigenvalue
equation in L² upgrades to the classical equation on closed
intervals with both endpoint traces. Conversely the classical
eigenfunctions give L² domain elements and the same operator
eigenvalue.

Suppressing consecutive edges and restoring their subdivisions
preserves values and derivative traces, including orientation reversal.
The positive eigenvalue set agrees in both directions with the
positive squared frequencies of the spine-and-pendant modes. Below
π/D, shooting gives the least root with lifted phase π. The positive
and negative endpoint comparisons give all tied opposite extrema
at distance D. The separate interval and central star arguments cover
the threshold π/D and arbitrary modes in its eigenspace. Thus existence
and the equality of the actual metric distance hold for arbitrary
opposite global extrema.

## Falsifier

An admissible finite metric tree and a nonzero first-positive real
Kirchhoff eigenfunction with two opposite global extrema at distance
strictly below the diameter would contradict the proved theorem. The
hypotheses and the distance equality refer to all points of the glued
graph.

## Evidence

The root theorem is
`Pineda42339.first_l2_kirchhoff_eigenfunction_all_extrema` in
`D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92`.
`diametral_tree_exists_first_l2_eigenvalue` supplies existence. A positive scalar belongs to the positive eigenvalue
set exactly when a nonzero domain vector satisfies the operator eigenvalue
equation, by representative independence. The domain representative is continuous, unique on a
nontrivial tree and attains its extrema, as proved in
`Operator/Topology`. The theorem applies to the one-dimensional
absolutely continuous representative characterization of the Sobolev
domain and to the least positive real eigenvalue. A distributional H²
identification and independent spectral-theoretic results on
nonnegativity and self-adjointness remain outside this checked closure.

[Lean root](../D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.lean) ·
[Scribe source](../Blueprint/D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.scribe.cs) ·
[Literature note](../Library/LinearAlgebra/pinedaetal2026spinalfiedler.md)

### Information-escape audit

The root family proof compiles. The source binding remains
`declared_unresolved` with `IE-C050 ClosedTruthReadout`, reason
`unclassified_form`, rule `source.dictionary_or_proof_coordinate`.
The selector needs coordinate 3 for the finite-type instance and
coordinate 5 for the tree proof. The binding certificate is missing.
The registration for `Pineda42339.rotate_polar` is `declared_validated`.
The other public theorem audits remain unfinished under the §3.9
linked-issue exception.
[Source registration issue #42417](https://github.com/the-omega-institute/trureturing/issues/42417)

## Triage

Tier 1 under §3.6 as a named question in a recent paper. The target
section of preregistration #42339 uses the Tier 2 label. The admission
basis is `open-problem-resolution`.
[Preregistration #42339](https://github.com/the-omega-institute/trureturing/issues/42339)

## ASSUMED-UNVERIFIED

Publication priority beyond the preregistered search remains unverified.
