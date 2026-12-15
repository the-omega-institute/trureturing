/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph
   mirror-E: none(waiver:structural-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: The eligible pair graph on a complement component has at most two components when it has an edge. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts

/-! # Components of the eligible pair graph -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicEligibleGraph

open Finset SimpleGraph SubcubicLogConcavity SubcubicComponentCounts

variable {V : Type*} {H : SimpleGraph V}

/-- Join two nontwins of a complement component when they have a common neighbor. -/
def eligibleGraph (C : H.ConnectedComponent) : SimpleGraph C where
  Adj a b := ¬ Twins H a.val b.val ∧ ∃ u, H.Adj u a.val ∧ H.Adj u b.val
  symm := ⟨fun _ _ ⟨ht, u, ha, hb⟩ =>
    ⟨fun h => ht fun w hwa hwb => (h w hwb hwa).symm, u, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 fun _ _ _ => Iff.rfl⟩

private theorem twins_compl {a b : V} : Twins Hᶜ a b ↔ Twins H a b := by
  constructor
  · intro h w hwa hwb
    have hw := h w hwa hwb
    rw [compl_adj, compl_adj] at hw
    exact not_iff_not.mp (by simpa [hwa, hwb] using hw)
  · intro h w hwa hwb
    rw [compl_adj, compl_adj]
    simpa [hwa, hwb] using (not_congr (h w hwa hwb))

/-- At ambient order at least five for a subcubic complement, the edges are precisely
the extendible successful pairs. -/
theorem adj_iff_mem_extendible [Fintype V] [DecidableEq V] [DecidableRel H.Adj]
    (hH : ∀ v, (H.neighborFinset v).card ≤ 3) (hn : 5 ≤ Fintype.card V)
    (C : H.ConnectedComponent) (a b : C) :
    (eligibleGraph C).Adj a b ↔ ({a.val, b.val} : Finset V) ∈ extendible H C 2 := by
  classical
  by_cases hab : a.val = b.val
  · have he : a = b := Subtype.ext hab
    subst b
    constructor
    · exact fun h => False.elim ((eligibleGraph C).irrefl h)
    · intro h
      have hc := (mem_whiteSets.mp (mem_filter.mp (mem_filter.mp h).1).1).1
      simp at hc
  have ha : a.val ∈ vertices H C := (mem_vertices H C _).mpr a.prop
  have hb : b.val ∈ vertices H C := (mem_vertices H C _).mpr b.prop
  have hsingle (z : C) := (mem_whiteSets.mp (mem_filter.mp
    ((mem_internal_one H hH hn C {z.val}).mpr
      ⟨z.val, (mem_vertices H C _).mpr z.prop, rfl⟩)).1).2
  have hpair := pair_forces_iff hab (hsingle a) (hsingle b)
  constructor
  · rintro ⟨ht, u, hua, hub⟩
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_whiteSets.mpr ⟨by simp [hab], hpair.mpr (fun h => ht (twins_compl.mp h))⟩,
        insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩⟩,
      u, insert_subset_iff.mpr ⟨(mem_neighborFinset _ _ _).mpr hua,
        singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hub)⟩⟩
  · intro h
    obtain ⟨hi, u, hu⟩ := mem_filter.mp h
    exact ⟨fun ht => hpair.mp (mem_whiteSets.mp (mem_filter.mp hi).1).2 (twins_compl.mpr ht),
      u, (mem_neighborFinset _ _ _).mp (hu (by simp)),
      (mem_neighborFinset _ _ _).mp (hu (by simp))⟩

private theorem twins_share_eligible {C : H.ConnectedComponent} {a b z : C}
    (ht : Twins H a.val b.val) (haz : (eligibleGraph C).Adj a z) :
    (eligibleGraph C).Adj b z := by
  obtain ⟨hne, u, hua, huz⟩ := haz
  have hbz : b.val ≠ z.val := by
    intro h
    exact hne (h ▸ ht)
  refine ⟨fun h => hne (twins_trans ht h), ?_⟩
  by_cases hub : u = b.val
  · subst u
    exact ⟨a.val, hua.symm, (ht z.val (fun h => hne (by rw [h]; intro w _ _; rfl))
      hbz.symm).mpr huz.symm |>.symm⟩
  · exact ⟨u, (ht u hua.ne hub).mp hua, huz⟩

private theorem eligible_along_two_edges {C : H.ConnectedComponent} {a b c : C}
    (hab : C.toSimpleGraph.Adj a b) (hbc : C.toSimpleGraph.Adj b c)
    (ha : ∃ z, (eligibleGraph C).Adj a z) :
    (eligibleGraph C).Reachable a c := by
  by_cases ht : Twins H a.val c.val
  · obtain ⟨z, hz⟩ := ha
    exact hz.reachable.trans (twins_share_eligible ht hz).symm.reachable
  · exact Adj.reachable (G := eligibleGraph C)
      ⟨ht, b.val, (show H.Adj a.val b.val from hab).symm, hbc⟩

private theorem eligible_of_reachable {C : H.ConnectedComponent} {a b : C}
    (hab : (eligibleGraph C).Reachable a b) (ha : ∃ z, (eligibleGraph C).Adj a z) :
    ∃ z, (eligibleGraph C).Adj b z := by
  rw [reachable_iff_reflTransGen] at hab
  induction hab with
  | refl => exact ha
  | tail _ h _ => exact ⟨_, h.symm⟩

private theorem adjacent_roots {C : H.ConnectedComponent}
    (he : ∃ a b, (eligibleGraph C).Adj a b) :
    ∃ a b, C.toSimpleGraph.Adj a b ∧
      (∃ z, (eligibleGraph C).Adj a z) ∧ (∃ z, (eligibleGraph C).Adj b z) := by
  obtain ⟨x, z, ht, y, hyx, hyz⟩ := he
  let b : C := ⟨y, C.mem_supp_of_adj_mem_supp x.prop hyx.symm⟩
  have bridge (a c : C) (hya : H.Adj y a.val) (hyc : H.Adj y c.val)
      (hac : (eligibleGraph C).Adj a c) {w : V}
      (hwc : w ≠ c.val) (hwa : H.Adj w a.val) (hwc' : ¬ H.Adj w c.val) :
      ∃ a b, C.toSimpleGraph.Adj a b ∧
        (∃ z, (eligibleGraph C).Adj a z) ∧ (∃ z, (eligibleGraph C).Adj b z) := by
    let d : C := ⟨w, C.mem_supp_of_adj_mem_supp a.prop hwa.symm⟩
    refine ⟨a, b, hya.symm, ⟨c, hac⟩, d, ?_⟩
    exact ⟨fun h => hwc' ((h c.val hyc.ne.symm hwc.symm).mp hyc.symm).symm,
      a.val, hya.symm, hwa.symm⟩
  have hd := ht
  unfold Twins at hd
  push Not at hd
  obtain ⟨w, hwx, hwz, h | h⟩ := hd
  · exact bridge x z hyx hyz ⟨ht, y, hyx, hyz⟩ hwz h.1 h.2
  · exact bridge z x hyz hyx (show (eligibleGraph C).Adj x z from ⟨ht, y, hyx, hyz⟩).symm
      hwx h.2 h.1

/-- Two roots cover all the eligible components when the eligible graph has an edge. -/
theorem eligible_two_roots (C : H.ConnectedComponent)
    (he : ∃ a b, (eligibleGraph C).Adj a b) :
    ∃ a b : C, ∀ v : C, (eligibleGraph C).Reachable a v ∨ (eligibleGraph C).Reachable b v := by
  classical
  let Q := eligibleGraph C
  obtain ⟨a, b, hab, ha, hb⟩ := adjacent_roots he
  let covered (v : C) := Q.Reachable a v ∨ Q.Reachable b v
  have two {v w z : C} (hv : covered v)
      (hvw : C.toSimpleGraph.Adj v w) (hwz : C.toSimpleGraph.Adj w z) : covered z := by
    rcases hv with h | h
    · exact Or.inl (h.trans (eligible_along_two_edges hvw hwz (eligible_of_reachable h ha)))
    · exact Or.inr (h.trans (eligible_along_two_edges hvw hwz (eligible_of_reachable h hb)))
  have all (v : C) : covered v := by
    have h := C.connected_toSimpleGraph.preconnected a v
    rw [reachable_iff_reflTransGen] at h
    suffices covered v ∧ (∀ z, C.toSimpleGraph.Adj v z → covered z) from this.1
    induction h with
    | refl =>
      exact ⟨Or.inl Reachable.rfl, fun z hz => two (Or.inr Reachable.rfl) hab.symm hz⟩
    | tail _ h ih =>
      exact ⟨ih.2 _ h, fun _ hz => two ih.1 h hz⟩
  exact ⟨a, b, all⟩

/-- The eligible graph has at most two components when it has an edge. -/
theorem eligible_components_le_two (C : H.ConnectedComponent)
    (he : ∃ a b, (eligibleGraph C).Adj a b) :
    Nat.card (eligibleGraph C).ConnectedComponent ≤ 2 := by
  classical
  let Q := eligibleGraph C
  obtain ⟨a, b, all⟩ := eligible_two_roots C he
  let S : Finset Q.ConnectedComponent := {Q.connectedComponentMk a, Q.connectedComponentMk b}
  have huniv : ∀ c : Q.ConnectedComponent, c ∈ S := by
    intro c
    induction c using ConnectedComponent.ind with
    | _ v =>
      unfold S
      rw [mem_insert, mem_singleton, ConnectedComponent.eq, ConnectedComponent.eq]
      exact (all v).imp Reachable.symm Reachable.symm
  have : Finite Q.ConnectedComponent :=
    Finite.of_injective (fun c => (⟨c, huniv c⟩ : S)) (fun _ _ h => congrArg Subtype.val h)
  let := Fintype.ofFinite Q.ConnectedComponent
  rw [Nat.card_eq_fintype_card, ← card_univ, show univ = S from eq_univ_of_forall huniv |>.symm]
  exact (card_insert_le _ _).trans (by simp)

#print axioms adj_iff_mem_extendible
#print axioms eligible_two_roots
#print axioms eligible_components_le_two

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicEligibleGraph
