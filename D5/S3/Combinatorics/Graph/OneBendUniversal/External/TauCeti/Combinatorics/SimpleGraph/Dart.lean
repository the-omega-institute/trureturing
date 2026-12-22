/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Dart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Dart
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/SimpleGraph/Dart.lean.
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

public import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# Darts of a simple graph

The darts of a simple graph with tail `u` correspond to the neighbours of `u`: a dart is sent to
its head, and a neighbour `w` to the dart `u → w` (`SimpleGraph.dartOfNeighborSet`).

## Main definitions

* `SimpleGraph.dartFstEquivNeighborSet`: the equivalence between the darts with tail `u` and the
  neighbour set of `u`.

## Main results

* `SimpleGraph.DartAdj.edge_ne_iff`: two consecutive darts have different edges exactly when the
  second is not the reverse of the first.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The darts with tail `u` are the neighbours of `u`: a dart is sent to its head. -/
def dartFstEquivNeighborSet (u : V) :
    {d : G.Dart // d.fst = u} ≃ G.neighborSet u where
  toFun d := ⟨d.1.snd, (G.mem_neighborSet _ _).2 (Eq.mp (congrArg (G.Adj · d.1.snd) d.2) d.1.adj)⟩
  invFun w := ⟨G.dartOfNeighborSet u w, rfl⟩
  left_inv d := by
    obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := d
    rfl
  right_inv _ := rfl

end SimpleGraph
