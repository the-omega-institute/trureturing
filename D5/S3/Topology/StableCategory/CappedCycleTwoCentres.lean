/- GID: D5/S3/Topology/StableCategory/CappedCycleTwoCentres
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CappedCycleTwoCentres
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two retained centres suffice to initiate folds at long and isolated gaps. -/

module

public import D5.S3.Topology.StableCategory.CappedCycleSupport

/-! Folds in capped cycles when only two centres are available. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.CappedCycleTwoCentres

open CappedCycleSupport

variable {n : ℕ}

private theorem mem_centres_iff {p : Vertex n} :
    p ∈ centres n ↔ ∃ q : ZMod 3, Sum.inl q = p := by
  simp only [centres, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]

private theorem pivot_of_link_mem_cap {h3 : 3 ∣ n} {i x : ZMod n}
    (hx : Sum.inr x ∈ capFacet h3 i) : i = x - 1 ∨ i = x ∨ i = x + 1 := by
  simp only [capFacet, Finset.mem_insert, Finset.mem_erase] at hx
  rcases hx with h | h | h | h
  · have he := Sum.inr.inj h
    exact Or.inr (Or.inr (by rw [he, sub_add_cancel]))
  · exact Or.inr (Or.inl (Sum.inr.inj h).symm)
  · have he := Sum.inr.inj h
    exact Or.inl (by rw [he, add_sub_cancel_right])
  · obtain ⟨q, hq⟩ := mem_centres_iff.mp h.2
    exact (Sum.inl_ne_inr hq).elim

/-- At the fixed endpoint `x` of a gap of length at least two, at most one
incident cap can retain both tips. Two retained centres suffice to choose a
centre that can be adjoined to every supported face through `x`. -/
theorem exists_centre_fold_of_two_missing_links {h3 : 3 ∣ n}
    {S : Finset (Vertex n)} {x : ZMod n} (htwo : 1 < (centres n ∩ S).card)
    (hgap : (Sum.inr (x - 1) ∉ S ∧ Sum.inr (x - 2) ∉ S) ∨
      (Sum.inr (x + 1) ∉ S ∧ Sum.inr (x + 2) ∉ S)) :
    ∃ p ∈ centres n ∩ S, ∀ F : Finset (Vertex n),
      F ∈ cappedCycleOn h3 S → Sum.inr x ∈ F → insert p F ∈ cappedCycleOn h3 S := by
  have fold (i : ZMod n) (inactive : ∀ j : ZMod n, j ≠ i →
      Sum.inr x ∈ capFacet h3 j → Sum.inr (j - 1) ∉ S ∨ Sum.inr (j + 1) ∉ S) :
      ∃ p ∈ centres n ∩ S, ∀ F : Finset (Vertex n),
        F ∈ cappedCycleOn h3 S → Sum.inr x ∈ F → insert p F ∈ cappedCycleOn h3 S := by
    obtain ⟨p, hp, hpi⟩ := Finset.exists_mem_ne htwo (residueCentre h3 i)
    obtain ⟨hpcentre, hpS⟩ := Finset.mem_inter.mp hp
    refine ⟨p, hp, fun F hF hx => ?_⟩
    refine insert_centre_mem_of_missing_tips hpcentre hpS ?_ hF hx
    intro j hj hxj
    exact inactive j (fun he => hpi (hj.trans (congrArg (residueCentre h3) he))) hxj
  rcases hgap with ⟨hnear, hfar⟩ | ⟨hnear, hfar⟩
  · refine fold (x + 1) ?_
    intro j hj hxj
    rcases pivot_of_link_mem_cap hxj with rfl | rfl | rfl
    · exact Or.inl (by rwa [sub_sub, one_add_one_eq_two])
    · exact Or.inl hnear
    · exact (hj rfl).elim
  · refine fold (x - 1) ?_
    intro j hj hxj
    rcases pivot_of_link_mem_cap hxj with rfl | rfl | rfl
    · exact (hj rfl).elim
    · exact Or.inr hnear
    · exact Or.inr (by rwa [add_assoc, one_add_one_eq_two])

/-- When `c` is the sole missing link, a distance-two link folds to its
intervening residue centre. Both tips of `c` survive the deletion. -/
theorem exists_distance_two_fold_of_sole_missing_pivot {h3 : 3 ∣ n} (hn : 6 ≤ n)
    {S : Finset (Vertex n)} {c : ZMod n} (htwo : 1 < (centres n ∩ S).card)
    (hc : Sum.inr c ∉ S) (hselected : ∀ x : ZMod n, x ≠ c → Sum.inr x ∈ S) :
    ∃ (x : ZMod n) (p : Vertex n),
      ((x = c - 2 ∧ p = residueCentre h3 (c - 1)) ∨
        (x = c + 2 ∧ p = residueCentre h3 (c + 1))) ∧
      Sum.inr x ∈ S ∧ p ∈ centres n ∩ S ∧
      ({Sum.inr (c - 1), Sum.inr (c + 1)} : Finset (Vertex n)) ⊆ S.erase (Sum.inr x) ∧
      ∀ F : Finset (Vertex n),
        F ∈ cappedCycleOn h3 S → Sum.inr x ∈ F → insert p F ∈ cappedCycleOn h3 S := by
  have retained : residueCentre h3 (c - 1) ∈ centres n ∩ S ∨
      residueCentre h3 (c + 1) ∈ centres n ∩ S := by
    obtain ⟨p, hp, hpc⟩ := Finset.exists_mem_ne htwo (residueCentre h3 c)
    obtain ⟨q, rfl⟩ := mem_centres_iff.mp (Finset.mem_inter.mp hp).1
    let r := ZMod.castHom h3 (ZMod 3)
    have classify : ∀ u v : ZMod 3, u = v ∨ u = v - 1 ∨ u = v + 1 := by decide
    rcases classify q (r c) with he | he | he
    · exact (hpc (congrArg Sum.inl he)).elim
    · left
      have hq : q = r (c - 1) := by rw [map_sub, map_one]; exact he
      have hpq : (Sum.inl q : Vertex n) = residueCentre h3 (c - 1) := congrArg Sum.inl hq
      rwa [← hpq]
    · right
      have hq : q = r (c + 1) := by rw [map_add, map_one]; exact he
      have hpq : (Sum.inl q : Vertex n) = residueCentre h3 (c + 1) := congrArg Sum.inl hq
      rwa [← hpq]
  -- The two candidates, the two tips and the pivot occupy offsets 0 through 4.
  let offset (j : ℕ) : ZMod n := c - 2 + (j : ZMod n)
  have offset_ne (a b : ℕ) (h : a < 5 ∧ b < 5 ∧ a ≠ b) :
      offset a ≠ offset b := by
    obtain ⟨ha, hb, hab⟩ := h
    intro he
    change c - 2 + (a : ZMod n) = c - 2 + (b : ZMod n) at he
    have hv := congrArg ZMod.val (add_left_cancel he)
    rw [ZMod.val_natCast_of_lt (show a < n by omega),
      ZMod.val_natCast_of_lt (show b < n by omega)] at hv
    exact hab hv
  have h0 : offset 0 = c - 2 := by simp only [offset, Nat.cast_zero, add_zero]
  have h1 : offset 1 = c - 1 := by
    change c - 2 + ((1 : ℕ) : ZMod n) = c - 1
    rw [Nat.cast_one, ← one_add_one_eq_two, ← sub_sub, sub_add_cancel]
  have h2 : offset 2 = c := by
    exact sub_add_cancel c 2
  have h3' : offset 3 = c + 1 := by
    change c - 2 + 3 = c + 1
    rw [← two_add_one_eq_three, ← add_assoc, sub_add_cancel]
  have h4 : offset 4 = c + 2 := by
    change c - 2 + 4 = c + 2
    rw [← two_add_two_eq_four, ← add_assoc, sub_add_cancel]
  have tips_survive (x : ZMod n) (hleft : x ≠ c - 1) (hright : x ≠ c + 1) :
      ({Sum.inr (c - 1), Sum.inr (c + 1)} : Finset (Vertex n)) ⊆ S.erase (Sum.inr x) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · refine Finset.mem_erase.mpr ⟨fun he => hleft (Sum.inr.inj he).symm, hselected _ ?_⟩
      simpa only [h1, h2] using offset_ne 1 2 (by decide)
    · refine Finset.mem_erase.mpr ⟨fun he => hright (Sum.inr.inj he).symm, hselected _ ?_⟩
      simpa only [h3', h2] using offset_ne 3 2 (by decide)
  rcases retained with hp | hp
  · refine ⟨c - 2, residueCentre h3 (c - 1), Or.inl ⟨rfl, rfl⟩,
      hselected _ ?_, hp, tips_survive _ ?_ ?_, ?_⟩
    · simpa only [h0, h2] using offset_ne 0 2 (by decide)
    · simpa only [h0, h1] using offset_ne 0 1 (by decide)
    · simpa only [h0, h3'] using offset_ne 0 3 (by decide)
    · intro F hF hx
      refine insert_capCentre_mem_of_missing_tip (Finset.mem_inter.mp hp).2 ?_ ?_ hF hx
      · rw [← one_add_one_eq_two, ← sub_sub]
        exact Finset.mem_insert_self _ _
      · exact Or.inr (by rwa [sub_add_cancel])
  · refine ⟨c + 2, residueCentre h3 (c + 1), Or.inr ⟨rfl, rfl⟩,
      hselected _ ?_, hp, tips_survive _ ?_ ?_, ?_⟩
    · simpa only [h4, h2] using offset_ne 4 2 (by decide)
    · simpa only [h4, h1] using offset_ne 4 1 (by decide)
    · simpa only [h4, h3'] using offset_ne 4 3 (by decide)
    · intro F hF hx
      refine insert_capCentre_mem_of_missing_tip (Finset.mem_inter.mp hp).2 ?_ ?_ hF hx
      · simp only [capFacet, Finset.mem_insert]
        exact Or.inr (Or.inr (Or.inl (by rw [add_assoc, one_add_one_eq_two])))
      · exact Or.inl (by rwa [add_sub_cancel_right])

end D5.S3.Topology.StableCategory.CappedCycleTwoCentres
