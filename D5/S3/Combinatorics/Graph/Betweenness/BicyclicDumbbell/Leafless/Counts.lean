/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/Counts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compute pair counts when there is one degree-four vertex. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal

open SimpleGraph Finset MostafaPerfectReversal

namespace MostafaWedge

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Exactly the pairs containing the unique higher vertex are concordant. -/
theorem counts_of_strict_hub (d : V → ℕ) (b : V → ℚ) (hub : V) {low high : ℕ}
    (hlt : low < high) (hhigh : d hub = high)
    (hlow : ∀ x, x ≠ hub → d x = low) (hb : ∀ x, x ≠ hub → b x < b hub) :
    discordant d b = 0 ∧ concordant d b = Fintype.card V - 1 := by
  have signs {a c : V} (hne : a ≠ c) :
      0 ≤ comparison d b (a, c) ∧
        (0 < comparison d b (a, c) ↔ a = hub ∨ c = hub) := by
    by_cases ha : a = hub
    · subst a
      have hd : (low : ℚ) < high := by exact_mod_cast hlt
      have hp : 0 < comparison d b (hub, c) := by
        simp only [comparison, hhigh, hlow c hne.symm]
        exact mul_pos (sub_pos.mpr hd) (sub_pos.mpr (hb c hne.symm))
      exact ⟨hp.le, by simp [hp]⟩
    · by_cases hc : c = hub
      · subst c
        have hd : (low : ℚ) < high := by exact_mod_cast hlt
        have hp : 0 < comparison d b (a, hub) := by
          simp only [comparison, hhigh, hlow a ha]
          exact mul_pos_of_neg_of_neg (sub_neg.mpr hd) (sub_neg.mpr (hb a ha))
        exact ⟨hp.le, by simp [hp]⟩
      · simp [comparison, ha, hc, hlow a ha, hlow c hc]
  have hd0 : discordant d b = 0 := by
    unfold discordant
    rw [filter_false_of_mem, card_empty]
    intro p hp
    have hsort : p.1 < p.2 := by simpa [pairs] using hp
    exact not_lt_of_ge (signs hsort.ne).1
  have hmem {a c : V} :
      (a, c) ∈ (pairs.filter fun p => 0 < comparison d b p) ↔
        a < c ∧ (a = hub ∨ c = hub) := by
    simp only [pairs, mem_filter, mem_univ, true_and]
    exact and_congr_right fun h => (signs h.ne).2
  refine ⟨hd0, ?_⟩
  unfold concordant
  rw [← card_univ, ← card_erase_of_mem (mem_univ hub)]
  let f (v : V) : V × V := if v < hub then (v, hub) else (hub, v)
  symm
  refine card_bij (fun v _ => f v) ?_ ?_ ?_
  · intro v hv
    have hn := (mem_erase.mp hv).1
    rcases lt_or_gt_of_ne hn with hl | hg
    · rw [show f v = (v, hub) from ite_eq_left hl]
      exact hmem.mpr ⟨hl, Or.inr rfl⟩
    · rw [show f v = (hub, v) from ite_eq_right (not_lt_of_ge hg.le)]
      exact hmem.mpr ⟨hg, Or.inl rfl⟩
  · intro v hv w hw he
    let getOther (p : V × V) := if p.1 = hub then p.2 else p.1
    have recover (z : V) (hz : z ∈ univ.erase hub) : getOther (f z) = z := by
      by_cases hl : z < hub
      · simp [getOther, f, hl, (mem_erase.mp hz).1]
      · simp [getOther, f, hl]
    exact (recover v hv).symm.trans ((congrArg getOther he).trans (recover w hw))
  · rintro ⟨a, c⟩ hp
    obtain ⟨horder, hcases⟩ := hmem.mp hp
    rcases hcases with rfl | rfl
    · exact ⟨c, mem_erase.mpr ⟨horder.ne.symm, mem_univ _⟩,
        ite_eq_right (not_lt_of_ge horder.le)⟩
    · exact ⟨a, mem_erase.mpr ⟨horder.ne, mem_univ _⟩, ite_eq_left horder⟩

end MostafaWedge
