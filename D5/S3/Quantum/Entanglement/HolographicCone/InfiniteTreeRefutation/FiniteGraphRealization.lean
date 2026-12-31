/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/FiniteGraphRealization
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/FiniteGraphRealization
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Tree topology and acyclic support -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel

/-! Tree topology and acyclic support -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine.maxLineLength 140

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

public section

/-- A graph on an arbitrary finite vertex type, with an explicit finite indexing.
As in GraphModel, N counts physical parties; the boundary has N + 1 colors. -/
structure HolographicGraph (N : ℕ) (V : Type) [Fintype V] where
  model : GraphModel N
  index : V ≃ Fin model.numVerts

instance {N : ℕ} {V : Type} [Fintype V] : CoeOut (HolographicGraph N V) (GraphModel N) :=
  ⟨HolographicGraph.model⟩

namespace HolographicGraph

noncomputable def ofWeights {N : ℕ} {V : Type} [Fintype V]
    (w : V → V → ℝ) (hn : ∀ u v, 0 ≤ w u v)
    (hs : ∀ u v, w u v = w v u) (hd : ∀ u, w u u = 0)
    (label : V → Option (Fin (N + 1))) (ha : ∀ p, ∃ v, label v = some p) :
    HolographicGraph N V where
  model := {
    numVerts := Fintype.card V
    w u v := w ((Fintype.equivFin V).symm u) ((Fintype.equivFin V).symm v)
    nonneg u v := hn _ _
    symm u v := hs _ _
    diag u := hd _
    label v := label ((Fintype.equivFin V).symm v)
    appears p := by
      obtain ⟨v,hv⟩ := ha p
      exact ⟨Fintype.equivFin V v, by simpa using hv⟩ }
  index := Fintype.equivFin V

@[expose] def ofModel {N : ℕ} (G : GraphModel N) : HolographicGraph N (Fin G.numVerts) :=
  ⟨G, Equiv.refl _⟩

@[expose] def weight {N : ℕ} {V : Type} [Fintype V] (G : HolographicGraph N V) (u v : V) : ℝ :=
  G.model.w (G.index u) (G.index v)

@[expose] def boundaryLabel {N : ℕ} {V : Type} [Fintype V] (G : HolographicGraph N V) (v : V) :
    Option (Fin (N + 1)) := G.model.label (G.index v)

end HolographicGraph

noncomputable abbrev minCutEntropy {N : ℕ} {V : Type} [Fintype V]
    (G : HolographicGraph N V) := entropy G.model

/-- Realizations allow arbitrary finite size and nonnegative capacities. -/
def HasFiniteTreeRealization (N : ℕ) (S : Finset (Fin (N + 1)) → ℝ) : Prop :=
  ∃ G : GraphModel N, IsTreeModel G ∧ ∀ X, entropy G X = S X

/-- Forest refers to the full positive support, including disconnected support. -/
def HasFiniteForestRealization (N : ℕ) (S : Finset (Fin (N + 1)) → ℝ) : Prop :=
  ∃ G : GraphModel N, (support G).IsAcyclic ∧ ∀ X, entropy G X = S X

/-- Zero capacity edges connect the components of every finite forest into a tree. -/
theorem forest_isTreeModel {N : ℕ} (G : GraphModel N) (h : (support G).IsAcyclic) :
    IsTreeModel G := by
  classical
  obtain ⟨v,_⟩ := G.appears 0
  let : Nonempty (Fin G.numVerts) := ⟨v⟩
  obtain ⟨T, hsub, _, ht⟩ := (SimpleGraph.connected_top (V := Fin G.numVerts)).exists_isTree_le_of_le_of_isAcyclic
    (show support G ≤ ⊤ from le_top) h
  exact ⟨T,ht,hsub⟩

theorem finiteForest_iff_finiteTree {N : ℕ} (S : Finset (Fin (N + 1)) → ℝ) :
    HasFiniteForestRealization N S ↔ HasFiniteTreeRealization N S := by
  constructor
  · rintro ⟨G,hg,he⟩; exact ⟨G,forest_isTreeModel G hg,he⟩
  · rintro ⟨G,⟨T,ht,hs⟩,he⟩; exact ⟨G,ht.isAcyclic.anti hs,he⟩

end
end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
