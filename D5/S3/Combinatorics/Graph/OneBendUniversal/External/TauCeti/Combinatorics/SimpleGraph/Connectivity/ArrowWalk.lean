/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Connectivity/ArrowWalk
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Connectivity/ArrowWalk
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/SimpleGraph/Connectivity/ArrowWalk.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Decomposition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFounded
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Tactic.TypeStar
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Subquiver

/-!
# Walks of a simple graph as directed walks of its adjacency arrow family

The *adjacency arrow family* `SimpleGraph.AdjHom G` of a simple graph `G` has a single arrow from
`v` to `w` exactly when `v` and `w` are adjacent, so every edge gives one arrow in each direction.
Directed walks along it (`TauCeti.ArrowWalk`) are the objects on which the network theory runs,
including the directed forms of Menger's theorem.

This file identifies the walks of `G` with the directed walks of its adjacency arrow family
(`SimpleGraph.Walk.arrowWalkEquiv`). The identification preserves the length and the vertex
sequence, hence paths. Deleting a set `X` of vertices corresponds to avoiding it: reachability in
the subgraph induced on the complement of `X` is reachability along the adjacency arrow family
through walks visiting no vertex of `X`. This is what transports the vertex forms of Menger's
theorem from arrow families to simple graphs.

## Main definitions

* `SimpleGraph.AdjHom G`: the adjacency arrow family of `G`.
* `SimpleGraph.Walk.toArrowWalk`: a walk of `G` as a directed walk.
* `TauCeti.ArrowWalk.toWalk`: a directed walk of the adjacency arrow family as a walk of `G`.
* `SimpleGraph.Walk.arrowWalkEquiv`: these maps are inverse equivalences.

## Main results

* `SimpleGraph.Walk.vertices_toArrowWalk` and `TauCeti.ArrowWalk.support_toWalk`: the
  identification preserves vertex sequences.
* `SimpleGraph.Walk.isPath_toArrowWalk_iff` and `TauCeti.ArrowWalk.isPath_toWalk_iff`: it preserves
  and reflects paths.
* `SimpleGraph.reachable_iff_nonempty_arrowWalk`: reachability in `G` is reachability along the
  adjacency arrow family.
* `SimpleGraph.reachable_induce_iff`: two vertices of a vertex set `S` are reachable in the
  subgraph induced on `S` exactly when some walk between them stays in `S`.
* `SimpleGraph.reachableAvoiding_singleton_adjHom_iff`: avoiding one vertex along the adjacency
  arrow family is witnessed by a simple-graph walk whose support avoids that vertex.
* `TauCeti.ReachableAvoiding.reachable`: avoiding vertices still implies ordinary simple-graph
  reachability.
* `SimpleGraph.reachable_induce_compl_iff`: reachability after deleting a set `X` of vertices is
  reachability along the adjacency arrow family avoiding `X`.
-/

public section

universe u

namespace SimpleGraph

variable {V : Type u} (G : SimpleGraph V)

variable {G}

namespace Walk

variable {u v w : V}

end Walk

end SimpleGraph

namespace TauCeti.ArrowWalk

open SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

variable {u v w : V}

end TauCeti.ArrowWalk

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

namespace Walk

variable {u v : V}

end Walk

/-! ### Reachability -/

variable {s t : V}

/-- Two vertices of a set `S` are reachable in the subgraph induced on `S` exactly when some walk
of `G` between them visits only vertices of `S`. -/
theorem reachable_induce_iff {S : Set V} {s t : S} :
    (G.induce S).Reachable s t ↔ ∃ p : G.Walk s t, ∀ v ∈ p.support, v ∈ S := by
  refine ⟨fun ⟨q⟩ ↦ ⟨q.map (Embedding.induce S).toHom, fun v hv ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.induce S hp⟩⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 (q.support_map (Embedding.induce S).toHom ▸ hv)
  exact x.2

end SimpleGraph
