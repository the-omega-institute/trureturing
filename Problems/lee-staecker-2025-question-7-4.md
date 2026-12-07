---
slug: lee-staecker-2025-question-7-4
bibkey: leestaecker2025digitalhomotopy
doi: 10.48550/arXiv.2509.03023
url: https://arxiv.org/html/2509.03023v2#S7.Thmthm4
triage: theorem
motivation_gids:
  - D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.question74
---

# Lee–Staecker Question 7.4

## Problem

Given a finite 1-reducible digital image \(X\), must there be a point
\(p\in X\) such that \(X\) and \(X\setminus\{p\}\) are 1-homotopy
equivalent? The planar coordinate-adjacency formulation uses the
conventions of Section 2. [Fixed v2, Question 7.4](https://arxiv.org/html/2509.03023v2#S7.Thmthm4) · [Issue #37189](https://github.com/the-omega-institute/trureturing/issues/37189)

| Source clause | Lean interpretation |
| --- | --- |
| Finite planar image | `X : Set (Fin 2 → ℤ)` with `Finite X` on its point subtype. |
| Coordinate adjacency | `coordinateAdjacent u` counts the coordinates that change and bounds every change in absolute value by one. Equality is admitted. The planar cases are `u = 1` and `u = 2`. |
| Continuous maps and 1-homotopy | `RelHom` preserves adjacency. `HomotopyIn n` gives `n + 1` continuous maps with adjacent consecutive images pointwise and specified endpoints. |
| 1-reducible | `OneReducible u X` provides a finite digital image `Z` with `Nat.card Z < Nat.card X` and maps witnessing `HomotopyEquiv`. |
| Delete one point | A witness `p : X` gives the literal set difference `X \ {p.val}` with inherited adjacency, and the inclusion preserves ambient coordinates. |
| 1-homotopy equivalence | The inclusion and a continuous map into the punctured image give both required composites. Each is joined to its identity by `HomotopyIn 1`. |

## Motivation

A homotopy to a smaller image can omit several points. The question
asks for a single deletion preserving the same homotopy type.

## Gap

A map with proper image need only take values in the punctured image.
That image inherits adjacency, so the pointwise homotopy condition
survives both corestriction and restriction.

## Route

Take the first non-surjective time slice on a homotopy from the identity
to the composite through a smaller image. The preceding slice permutes
the points and their ordered adjacent pairs, so its inverse preserves
adjacency. Precomposing by the inverse yields a non-surjective self-map
one step from the identity. Choose an omitted point. Corestrict the
self-map to the punctured image and use the literal inclusion for the
reverse map. The pointwise adjacency condition gives both one-step
homotopies.

## Falsifier

A finite 1-reducible planar image for which every single-point deletion
fails to preserve the 1-homotopy type would refute Question 7.4. For the
strengthened statement it would suffice that every literal inclusion
fails to admit a continuous homotopy inverse with both composite
homotopies of one step.

## Evidence

The theorem `question74` proves the affirmative statement with the
literal inclusion and the two one-step homotopies.
[Lean source](../D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74.lean)

## Triage

### What the proof establishes

The finite-relation argument corestricts the normalized map into any
induced subset containing its image. The planar result chooses the
complement of exactly one omitted point. The coordinate predicate is
defined for all natural cutoffs and applies in particular to the two
planar adjacency choices from the source.

## ASSUMED-UNVERIFIED

Publication priority for the exact answer remains open. The checked
question and numbering are from the fixed preprint. Correspondence with
the full journal text has yet to be verified.
[Versioned preprint](https://arxiv.org/html/2509.03023v2#S7.Thmthm4)
