---
slug: borsich-chocano-2026-weak-beat-points
bibkey: borsichchocano2026alexandroff
doi: 10.48550/arXiv.2604.26730
url: https://arxiv.org/html/2604.26730v3#S4.SS1.p9.1
triage: theorem
motivation_gids:
  - D5/S3/Topology/TopologicalGroups/WeakBeatPoints.weakBeatPoint_classification
---

# Weak beat points in Alexandroff paratopological groups

## Problem

The unnumbered open problem after Theorem 4.8 in §4.1 asks, “can we
characterize non-compact Alexandroff paratopological groups with a weak beat
point?” Section 2 assumes Alexandroff spaces are T₀ unless otherwise stated.
[arXiv:2604.26730v3](../Library/Topology/borsichchocano2026alexandroff.md) · [#37239](https://github.com/the-omega-institute/trureturing/issues/37239)

### Statement echo

| Source clause | Lean interpretation |
| --- | --- |
| T₀ Alexandroff paratopological group | `[TopologicalSpace G] [Group G] [T0Space G] [AlexandrovDiscrete G] [ContinuousMul G]`. The multiplication on the product is continuous. |
| Noncompact | `¬ CompactSpace G`. The classification holds for all groups above and therefore for this subclass. |
| Punctured minimal open neighborhood of `g` | `nhdsKer ({g} : Set G) \ {g}` with its subtype topology. |
| Punctured minimal closed neighborhood of `g` | `closure ({g} : Set G) \ {g}` with its subtype topology. |
| Weak beat point | At least one of those two subspaces satisfies `ContractibleSpace`. |
| Characterization | A weak beat point exists if and only if the topology is nondiscrete. In the nondiscrete case, both punctured neighborhoods of every point are contractible. |

## Motivation

Ordinary beat points depend on extrema of punctured neighborhoods. The weak
condition concerns the homotopy types of those neighborhoods and can be
decided from discreteness.

## Gap

The group structure must supply a contraction of each strict neighborhood in
the subspace topology. Pointwise order comparisons provide the required
homotopies through the ordinary real unit interval.

## Route

The minimal open neighborhoods are principal lower sets for the
specialization order with the paper's orientation. Fixed translations are
homeomorphisms, so multiplication on either side preserves this order.
A strict comparison in a nondiscrete group gives an element $a>1$.
On the positive cone, $x\mapsto xa$ lies above both $x$ and $a$.
On the negative cone, $x\mapsto xa^{-1}$ lies below both $x$ and $a^{-1}$.
The resulting endpoint homotopies contract the two cones. Left translation
carries them to the corresponding punctured neighborhoods at any point.
For a discrete topology the two punctured neighborhoods are empty, so
neither is contractible.

## Falsifier

A noncompact discrete group with a weak beat point or a noncompact
nondiscrete group without one would refute the characterization. A
nondiscrete group with either punctured neighborhood noncontractible at
any point would refute the stronger clause.

## Evidence

The theorem gives the existence equivalence and the contraction of both
punctured neighborhoods at every point in the nondiscrete case.
[Lean source](../D5/S3/Topology/TopologicalGroups/WeakBeatPoints.lean)

## Triage

The classification answers the question for noncompact groups. Compact
groups satisfy the same characterization. The group hypotheses allow
nonabelian groups and require continuity of multiplication only.
[Lean source](../D5/S3/Topology/TopologicalGroups/WeakBeatPoints.lean)

## ASSUMED-UNVERIFIED

Worldwide novelty and publication priority remain open. The bounded
literature search found no equivalent classification in the versions of
the source paper or in the inspected preprints 2605.29347v2 and 2611.30856v1.
The final journal version associated with 2605.29347 remains outside that
full-text check. This is a limit on the priority claim.
[2605.29347v2](https://arxiv.org/abs/2605.29347v2) · [2611.30856v1](https://arxiv.org/abs/2611.30856v1) · [Journal DOI](https://doi.org/10.1016/j.bulsci.2026.103964)
