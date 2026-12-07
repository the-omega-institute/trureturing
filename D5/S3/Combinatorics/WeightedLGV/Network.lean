/- GID: D5/S3/Combinatorics/WeightedLGV/Network
   generality: G
   mirror-B: D5/B/S3/Combinatorics/WeightedLGV/Network
   mirror-E: none(waiver:source-equivalent-ranked-quiver-lgv)
   anchors: [alexandersson2026leanlgv]
   utility: none
   digest: Source-equivalent concrete signed weighted LGV proof closure for finite ranked quivers. -/

/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson

Modified for trureturing: source-equivalent adoption of the selected signed
ranked-quiver proof closure; receiving import/module ownership and scope only.
Source: PerAlexandersson/LeanLGV, commit
8a93de012a16f3429a28a7e54e13d693cfeb74e1.
Full supplier license: docs/reports/lgv-suppliers/LeanLGV-LICENSE.txt.
-/


import D5.S3.Combinatorics.WeightedLGV.Finite
import D5.S3.Combinatorics.WeightedLGV.Path
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Combinatorics.Quiver.Path.Weight

/-!
# Finite ranked quiver networks

This file turns a finite quiver with a strictly decreasing vertex rank into the
abstract finite path network used by `LGV.Finite`. It also defines the standard
vertex-disjointness relation and records the path-weight algebra used by a
tail swap.
-/



namespace LGV

open Quiver

noncomputable section

universe u v w

/-- A finite weighted quiver whose arrows strictly decrease a natural-valued
rank, with designated sources and sinks. -/
structure RankedQuiverNetwork (R : Type u) (V : Type v) (ι : Type w)
    [Quiver V] where
  source : ι → V
  sink : ι → V
  rank : V → ℕ
  rank_decreases : ∀ {a b : V}, (a ⟶ b) → rank b < rank a
  edgeWeight : ∀ {a b : V}, (a ⟶ b) → R

namespace RankedQuiverNetwork

variable {R : Type u} {V : Type v} {ι : Type w}
variable [Quiver V]

/-- Forget the quiver presentation and retain the finite path-network data. -/
@[reducible] def toFinitePathNetwork [Monoid R] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)]
    (N : RankedQuiverNetwork R V ι) :
    FinitePathNetwork R ι where
  Path i j := Quiver.Path (N.source i) (N.sink j)
  instFintypePath i j :=
    Quiver.Path.fintypeOfRank N.rank N.rank_decreases (N.source i) (N.sink j)
  weight := Quiver.Path.weight N.edgeWeight

@[simp] theorem toFinitePathNetwork_weight
    [Monoid R] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (N : RankedQuiverNetwork R V ι) {i j : ι}
    (p : Quiver.Path (N.source i) (N.sink j)) :
    N.toFinitePathNetwork.weight p = Quiver.Path.weight N.edgeWeight p :=
  rfl

/-- The weighted path matrix of a ranked quiver network. -/
def pathMatrix [Semiring R] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)]
    (N : RankedQuiverNetwork R V ι) :
    Matrix ι ι R :=
  N.toFinitePathNetwork.matrix

/-- The finite set of vertices visited by a quiver path, including endpoints. -/
def vertexFinset [DecidableEq V] {a b : V}
    (p : Quiver.Path a b) : Finset V :=
  p.vertices.toFinset

@[simp] theorem mem_vertexFinset [DecidableEq V]
    {a b : V} (p : Quiver.Path a b) (x : V) :
    x ∈ vertexFinset p ↔ x ∈ p.vertices := by
  simp [vertexFinset]

/-- Two paths are vertex-disjoint when their complete vertex sets are disjoint. -/
def VertexDisjoint [DecidableEq V] {a b c d : V}
    (p : Quiver.Path a b) (q : Quiver.Path c d) : Prop :=
  Disjoint (vertexFinset p) (vertexFinset q)

@[simp] theorem not_vertexDisjoint_iff [DecidableEq V] {a b c d : V}
    (p : Quiver.Path a b) (q : Quiver.Path c d) :
    ¬ VertexDisjoint p q ↔ ∃ x : V, x ∈ p.vertices ∧ x ∈ q.vertices := by
  simp only [VertexDisjoint, Finset.not_disjoint_iff]
  simp [vertexFinset]

/-- Pairwise vertex-disjointness, expressed through the abstract ordered LGV API. -/
def SignedVertexDisjoint [Monoid R] [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)]
    {n : ℕ} (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily) : Prop :=
  FinitePathNetwork.SignedPairwiseDisjoint N.toFinitePathNetwork
    (fun p q => VertexDisjoint p q) family

instance instDecidablePredSignedVertexDisjoint [Monoid R]
    [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ}
    (N : RankedQuiverNetwork R V (Fin n)) :
    DecidablePred N.SignedVertexDisjoint := by
  intro family
  unfold SignedVertexDisjoint FinitePathNetwork.SignedPairwiseDisjoint
    FinitePathNetwork.PairwiseDisjoint VertexDisjoint vertexFinset
  infer_instance

/-- Swapping the two tails of paths meeting at `x` preserves their combined
multiplicative weight. -/
theorem weight_comp_mul_weight_comp_eq_swap [CommMonoid R]
    (N : RankedQuiverNetwork R V ι) {a b c d x : V}
    (p₁ : Quiver.Path a x) (p₂ : Quiver.Path x b)
    (q₁ : Quiver.Path c x) (q₂ : Quiver.Path x d) :
    Quiver.Path.weight N.edgeWeight (p₁.comp p₂) *
        Quiver.Path.weight N.edgeWeight (q₁.comp q₂) =
      Quiver.Path.weight N.edgeWeight (p₁.comp q₂) *
        Quiver.Path.weight N.edgeWeight (q₁.comp p₂) := by
  simp only [Quiver.Path.weight_comp]
  ac_rfl

end RankedQuiverNetwork

end

end LGV
