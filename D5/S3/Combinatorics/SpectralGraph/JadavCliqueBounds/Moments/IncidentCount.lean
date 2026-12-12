/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/IncidentCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/IncidentCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting ordered and unordered pairs of incident edges. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.MomentSums

/-! Counting ordered and unordered pairs of incident edges. -/

open Matrix
open scoped BigOperators
set_option autoImplicit false

namespace Jadav42427
noncomputable section
open Classical

def Incident {V : Type*} (e f : Edge V) : Prop :=
  ∃ a : V, a ∈ e.val ∧ a ∈ f.val

theorem shared_endpoint_unique {V : Type*} {e f : Edge V} (hef : e ≠ f)
    {a b : V} (hae : a ∈ e.val) (haf : a ∈ f.val)
    (hbe : b ∈ e.val) (hbf : b ∈ f.val) : a = b := by
  by_contra h
  exact hef (Subtype.ext (((Sym2.mem_and_mem_iff h).mp ⟨hae,hbe⟩).trans
    ((Sym2.mem_and_mem_iff h).mp ⟨haf,hbf⟩).symm))

abbrev Neighbor {V : Type*} (a : V) := {b : V // b ≠ a}

def neighborEdge {V : Type*} (a : V) : Neighbor a ↪ Edge V where
  toFun b := ⟨s(a,b.val), by simpa using b.property.symm⟩
  inj' := fun b c h ↦ Subtype.ext ((Sym2.mkEmbedding a).injective (congrArg Subtype.val h))

theorem mem_neighborEdge {V : Type*} (a : V) (b : Neighbor a) :
    a ∈ (neighborEdge a b).val := by
  change a ∈ s(a,b.val)
  exact Sym2.mem_mk_left _ _

theorem exists_neighborEdge {V : Type*} {a : V} {e : Edge V} (ha : a ∈ e.val) :
    ∃ b : Neighbor a, neighborEdge a b = e := by
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp ha
  have he : ¬ e.val.IsDiag := e.property
  rw [hb, Sym2.mk_isDiag_iff] at he
  exact ⟨⟨b, fun h ↦ he h.symm⟩, Subtype.ext hb.symm⟩

abbrev OrderedIncident (V : Type*) := {ef : DistinctPair (Edge V) // Incident ef.val.1 ef.val.2}

def orderedIncidentMap {V : Type*} (x : Σ a : V, DistinctPair (Neighbor a)) :
    OrderedIncident V :=
  ⟨⟨(neighborEdge x.1 x.2.val.1, neighborEdge x.1 x.2.val.2),
      fun h ↦ x.2.property ((neighborEdge x.1).injective h)⟩,
   ⟨x.1, mem_neighborEdge _ _, mem_neighborEdge _ _⟩⟩

def orderedIncidentEquiv (V : Type*) :
    (Σ a : V, DistinctPair (Neighbor a)) ≃ OrderedIncident V :=
  Equiv.ofBijective orderedIncidentMap ⟨by
    rintro ⟨a, ab⟩ ⟨c, cd⟩ h
    have h₁ : neighborEdge a ab.val.1 = neighborEdge c cd.val.1 :=
      congrArg (fun ef : OrderedIncident V ↦ ef.val.val.1) h
    have h₂ : neighborEdge a ab.val.2 = neighborEdge c cd.val.2 :=
      congrArg (fun ef : OrderedIncident V ↦ ef.val.val.2) h
    have hn : neighborEdge a ab.val.1 ≠ neighborEdge a ab.val.2 :=
      fun h ↦ ab.property ((neighborEdge a).injective h)
    have hac := shared_endpoint_unique hn
      (mem_neighborEdge a ab.val.1) (mem_neighborEdge a ab.val.2)
      (h₁ ▸ mem_neighborEdge c cd.val.1) (h₂ ▸ mem_neighborEdge c cd.val.2)
    subst c
    exact congrArg (Sigma.mk a) (Subtype.ext
      (Prod.ext ((neighborEdge a).injective h₁) ((neighborEdge a).injective h₂)))
  , by
    rintro ⟨⟨⟨e, f⟩, hef⟩, a, hae, haf⟩
    obtain ⟨b, hb⟩ := exists_neighborEdge hae
    obtain ⟨c, hc⟩ := exists_neighborEdge haf
    have hbc : b ≠ c := fun h ↦ hef (hb.symm.trans (h ▸ hc))
    exact ⟨⟨a, ⟨(b,c),hbc⟩⟩, Subtype.ext (Subtype.ext (Prod.ext hb hc))⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_neighbor (a : V) : Fintype.card (Neighbor a) = Fintype.card V - 1 := by
  simp [Neighbor]

theorem card_distinctPair (E : Type*) [Fintype E] [DecidableEq E] :
    Fintype.card (DistinctPair E) = 2 * (Fintype.card E).choose 2 := by
  let s : Finset (E × E) := (Finset.univ : Finset E).offDiag
  have hs : Fintype.card (DistinctPair E) = s.card :=
    Fintype.card_of_subtype s (by simp [s])
  rw [hs, ← Sym2.two_mul_card_image_offDiag, Sym2.card_image_offDiag, Finset.card_univ]

abbrev UnorderedIncident (V : Type*) :=
  {ef : Edge (Edge V) // ∃ a : V, ∀ e ∈ ef.val, a ∈ e.val}

def unorderedIncidentMap {V : Type*} (x : Σ a : V, Edge (Neighbor a)) :
    UnorderedIncident V := by
  let f := neighborEdge x.1
  refine ⟨⟨Sym2.map f x.2.val, ?_⟩, x.1, ?_⟩
  · change ¬ (Sym2.map f x.2.val).IsDiag
    exact fun h ↦ x.2.property ((Sym2.isDiag_map f.injective).mp h)
  · intro e he
    obtain ⟨b, _, rfl⟩ := Sym2.mem_map.mp he
    exact mem_neighborEdge _ b

def unorderedIncidentEquiv (V : Type*) :
    (Σ a : V, Edge (Neighbor a)) ≃ UnorderedIncident V :=
  Equiv.ofBijective unorderedIncidentMap ⟨by
    rintro ⟨a, ab⟩ ⟨c, cd⟩ h
    have hm := congrArg (fun ef : UnorderedIncident V ↦ ef.val.val) h
    change Sym2.map (neighborEdge a) ab.val = Sym2.map (neighborEdge c) cd.val at hm
    obtain ⟨b, b', hbb', rfl⟩ := exists_mkEdge ab
    change Sym2.map (neighborEdge a) s(b,b') = _ at hm
    rw [Sym2.map_mk] at hm
    have hc (e : Edge V) (he : e ∈ Sym2.map (neighborEdge c) cd.val) : c ∈ e.val := by
      obtain ⟨d, _, rfl⟩ := Sym2.mem_map.mp he
      exact mem_neighborEdge c d
    have hac := shared_endpoint_unique
      (fun h ↦ hbb' ((neighborEdge a).injective h))
      (mem_neighborEdge a b) (mem_neighborEdge a b')
      (hc _ (hm ▸ Sym2.mem_mk_left _ _)) (hc _ (hm ▸ Sym2.mem_mk_right _ _))
    subst c
    apply congrArg (Sigma.mk a)
    apply Subtype.ext
    exact (Sym2.map.injective (neighborEdge a).injective) (by simpa [mkEdge, Sym2.map_mk] using hm)
  , by
    rintro ⟨ef, a, ha⟩
    obtain ⟨e,f,hef,rfl⟩ := exists_mkEdge ef
    obtain ⟨b,hb⟩ := exists_neighborEdge (ha e (Sym2.mem_mk_left _ _))
    obtain ⟨c,hc⟩ := exists_neighborEdge (ha f (Sym2.mem_mk_right _ _))
    have hbc : b ≠ c := fun h ↦ hef (hb.symm.trans (h ▸ hc))
    refine ⟨⟨a, mkEdge b c hbc⟩, Subtype.ext (Subtype.ext ?_)⟩
    change s(neighborEdge a b, neighborEdge a c) = s(e,f)
    rw [hb, hc]⟩

theorem card_unorderedIncident :
    Fintype.card (UnorderedIncident V) =
      Fintype.card V * (Fintype.card V - 1).choose 2 := by
  rw [← Fintype.card_congr (unorderedIncidentEquiv V), Fintype.card_sigma]
  simp_rw [Sym2.card_diagSet_compl, card_neighbor]
  simp

theorem card_orderedIncident :
    Fintype.card (OrderedIncident V) = 2 * Fintype.card (UnorderedIncident V) := by
  rw [card_unorderedIncident, ← Fintype.card_congr (orderedIncidentEquiv V), Fintype.card_sigma]
  simp_rw [card_distinctPair, card_neighbor]
  simp [mul_left_comm]

end
end Jadav42427
