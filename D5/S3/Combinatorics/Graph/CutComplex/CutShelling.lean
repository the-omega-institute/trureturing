/- GID: D5/S3/Combinatorics/Graph/CutComplex/CutShelling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CutComplex/CutShelling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cut-complex shellability is equivalent to ordered deleted-set exchange. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort

/-!
# Ordered exchange for cut complexes

Definition 2.5 of Chandrakar describes faces by disjointness from a
disconnected deleted set. Here the face family includes the empty face when
there is a deleted-set witness. Section 2.3.1 uses the complement ridge
criterion and regards the void family as shellable.
-/

set_option autoImplicit false

namespace HexFour

variable {V : Type*} (G : SimpleGraph V) (k : ℕ)

/-- In a simple graph a four-cycle consists of two distinct vertices sharing
two distinct common neighbors. This excludes cycles with or without chords. -/
def NoFourCycle : Prop :=
  ∀ ⦃w x a b : V⦄, w ≠ x → a ≠ b →
    G.Adj w a → G.Adj x a → G.Adj w b → G.Adj x b → False

/-- The disconnected deleted sets, generalizing the ladder's
`LadderCut3Order.DisconnectedTriple`. -/
abbrev DisconnectedSet :=
  {T : Finset V // T.card = k ∧ ¬ (G.induce (↑T : Set V)).Connected}

section Finite

variable [Fintype V] [DecidableEq V]

/-- Faces from Definition 2.5, including the empty face when a witness exists. -/
def cutFaces : Set (Finset V) :=
  {F | ∃ T : DisconnectedSet G k, F ⊆ T.valᶜ}

private theorem maximal_cutFaces_iff (F : Finset V) :
    Maximal (· ∈ cutFaces G k) F ↔ ∃ T : DisconnectedSet G k, F = T.valᶜ := by
  have rank (T : DisconnectedSet G k) : T.valᶜ.card = Fintype.card V - k := by
    rw [Finset.card_compl, T.property.1]
  constructor
  · intro hF
    obtain ⟨T, hSub⟩ := hF.1
    exact ⟨T, Finset.Subset.antisymm hSub (hF.2 ⟨T, Finset.Subset.rfl⟩ hSub)⟩
  · rintro ⟨T, rfl⟩
    refine ⟨⟨T, Finset.Subset.rfl⟩, ?_⟩
    rintro F ⟨U, hFU⟩ hTF
    have hCard : F.card ≤ T.valᶜ.card :=
      (Finset.card_le_card hFU).trans_eq ((rank U).trans (rank T).symm)
    exact (Finset.eq_of_subset_of_card_le hTF hCard).symm.le

/-- Complementation identifies disconnected deleted sets with all maximal faces. -/
private def complementFacetEquiv :
    DisconnectedSet G k ≃ {F : Finset V // Maximal (· ∈ cutFaces G k) F} where
  toFun T := ⟨T.valᶜ, (maximal_cutFaces_iff G k _).mpr ⟨T, rfl⟩⟩
  invFun F := ⟨F.valᶜ, by
    obtain ⟨T, hT⟩ := (maximal_cutFaces_iff G k _).mp F.property
    rw [hT, compl_compl]
    exact T.property⟩
  left_inv T := Subtype.ext (compl_compl T.val)
  right_inv F := Subtype.ext (compl_compl F.val)

/-- A ridge omitting a vertex of the later facet corresponds to a singleton exchange. -/
private theorem complement_ridge_iff {T U : Finset V} {w : V} (hw : w ∉ T) :
    Uᶜ ∩ Tᶜ = Tᶜ \ {w} ↔ U \ T = {w} := by
  simp only [Finset.ext_iff, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff,
    Finset.mem_singleton]
  constructor
  · intro h x
    have hx := h x
    by_cases hEq : x = w
    · subst x
      tauto
    · tauto
  · intro h x
    have hx := h x
    tauto

/-- Finite pure shelling in the ridge formulation. Length zero implements
the paper's shellability convention for the void complex. -/
def HasCutShelling : Prop :=
  ∃ (n : ℕ) (facets : Fin n ≃ {F : Finset V // Maximal (· ∈ cutFaces G k) F}),
    (∀ i, (facets i).val.card = Fintype.card V - k) ∧
    ∀ ⦃i j⦄, i < j →
      ∃ l < j, ∃ w ∈ (facets j).val \ (facets i).val,
        (facets l).val ∩ (facets j).val = (facets j).val \ {w}

/-- Complementation transports shelling orders on facets and exchange orders on
deleted sets in both directions. -/
theorem hasCutShelling_iff_exists_exchange_order :
    HasCutShelling G k ↔
      ∃ order : LinearOrder (DisconnectedSet G k),
        ∀ ⦃S T : DisconnectedSet G k⦄, order.lt S T →
          ∃ U : DisconnectedSet G k, order.lt U T ∧
            ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
  classical
  constructor
  · rintro ⟨n, facets, _, ridge⟩
    let position := (complementFacetEquiv G k).trans facets.symm
    refine ⟨LinearOrder.lift' position position.injective, ?_⟩
    intro S T hST
    change position S < position T at hST
    obtain ⟨l, hlt, w, hw, hRidge⟩ := ridge hST
    have facetAt (U : DisconnectedSet G k) : (facets (position U)).val = U.valᶜ := by
      change (facets (facets.symm (complementFacetEquiv G k U))).val = _
      rw [facets.apply_symm_apply]
      rfl
    have hFacetL : (facets l).val = (position.symm l).valᶜ := by
      simpa only [position.apply_symm_apply] using facetAt (position.symm l)
    rw [facetAt T, facetAt S, compl_sdiff_compl] at hw
    rw [hFacetL, facetAt T] at hRidge
    refine ⟨position.symm l, ?_, w, hw,
      (complement_ridge_iff (Finset.mem_sdiff.mp hw).2).mp hRidge⟩
    change position (position.symm l) < position T
    simpa only [position.apply_symm_apply] using hlt
  · rintro ⟨order, exchange⟩
    let : LinearOrder (DisconnectedSet G k) := order
    let : Preorder (DisconnectedSet G k) := order.toPartialOrder.toPreorder
    let : LE (DisconnectedSet G k) := order.toLE
    let : LT (DisconnectedSet G k) := order.toLT
    let : Fintype (DisconnectedSet G k) := Fintype.ofFinite _
    let enumerate : Fin (Fintype.card (DisconnectedSet G k)) ≃o DisconnectedSet G k :=
      Fintype.orderIsoFinOfCardEq (DisconnectedSet G k) rfl
    refine ⟨_, enumerate.toEquiv.trans (complementFacetEquiv G k), ?_, ?_⟩
    · intro i
      change (enumerate i).valᶜ.card = _
      rw [Finset.card_compl, (enumerate i).property.1]
    · intro i j hij
      obtain ⟨U, hU, w, hw, hDiff⟩ := exchange (enumerate.lt_iff_lt.mpr hij)
      let l := enumerate.symm U
      have hl : enumerate l = U := enumerate.apply_symm_apply U
      have hlj : l < j := enumerate.lt_iff_lt.mp (hl.symm ▸ hU)
      refine ⟨l, hlj, w, ?_, ?_⟩
      · change w ∈ (enumerate j).valᶜ \ (enumerate i).valᶜ
        simpa only [compl_sdiff_compl] using hw
      · change (enumerate l).valᶜ ∩ (enumerate j).valᶜ = (enumerate j).valᶜ \ {w}
        rw [hl]
        exact (complement_ridge_iff (Finset.mem_sdiff.mp hw).2).mpr hDiff

end Finite
end HexFour
