/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeCutCoordinates
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeCutCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic cuts translate inclusive height and gap coordinates. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeInsertionFlow

set_option autoImplicit false

open Finset
open D5.S1.Words.AssociatedMersenne.CircularWords (cycAdd cycAdd_val)
open scoped BigOperators

namespace Kawabe.CyclicGapOrder

variable {n w : ℕ}

/-- Reindex positions starting just after `c`; `c` itself is the last position. -/
def cutPosition [NeZero n] (c : Fin n) : Fin n ≃ Fin n :=
  Equiv.addRight (c + 1)

theorem cutPosition_eq_cycAdd [NeZero n] (c t : Fin n) :
    cutPosition c t = cycAdd c (t.val + 1) := by
  apply Fin.ext
  change (t + (c + 1)).val = _
  simp only [Fin.add_def, cycAdd_val, Fin.val_one', Nat.add_mod_mod]
  ac_rfl

def cutWord [NeZero n] (c : Fin n) (u : Fin n → Bool) : Fin n → Bool :=
  u ∘ cutPosition c

theorem weight_cutWord [NeZero n] (c : Fin n) (u : Fin n → Bool) :
    weight (cutWord c u) = weight u := by
  unfold weight
  apply card_bij (fun t _ => cutPosition c t)
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
  · exact fun _ _ _ _ h => (cutPosition c).injective h
  · intro t ht
    obtain ⟨s, rfl⟩ := (cutPosition c).surjective t
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩

private theorem mem_rightArc_cut_iff [NeZero n] (c t a : Fin n) :
    cutPosition c a ∈ rightArc c (cutPosition c t) ↔ a ≤ t := by
  have hc := c.isLt
  have ht := t.isLt
  have ha := a.isLt
  have hv (b : Fin n) :
      (cutPosition c b).val =
        if c.val + (b.val + 1) < n then c.val + (b.val + 1)
        else c.val + (b.val + 1) - n := by
    have hb := b.isLt
    rw [cutPosition_eq_cycAdd, cycAdd_val]
    split
    · rename_i h
      exact Nat.mod_eq_of_lt h
    · rw [show c.val + (b.val + 1) = (c.val + (b.val + 1) - n) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
  by_cases h : c < cutPosition c t
  · rw [rightArc, ite_eq_left h, mem_Ioc]
    change (c.val < _ ∧ _ ≤ (cutPosition c t).val) ↔ a.val ≤ t.val
    change c.val < (cutPosition c t).val at h
    rw [hv t] at h ⊢
    rw [hv a]
    split at h <;> split <;> omega
  · rw [rightArc, ite_eq_right h, mem_union, mem_Ioi, mem_Iic]
    change (c.val < _ ∨ _ ≤ (cutPosition c t).val) ↔ a.val ≤ t.val
    change ¬ c.val < (cutPosition c t).val at h
    rw [hv t] at h ⊢
    rw [hv a]
    split at h <;> split <;> omega

theorem prefixCount_cutWord [NeZero n] (u : Fin n → Bool) (c t : Fin n) :
    prefixCount (cutWord c u) t = arcCount u c (cutPosition c t) := by
  change ((Iic t).filter fun a => cutWord c u a = true).card =
    ((rightArc c (cutPosition c t)).filter fun a => u a = true).card
  apply card_bij (fun a _ => cutPosition c a)
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_rightArc_cut_iff c t a).mpr (mem_Iic.mp ha), hb⟩
  · exact fun _ _ _ _ h => (cutPosition c).injective h
  · intro a ha
    obtain ⟨b, rfl⟩ := (cutPosition c).surjective a
    obtain ⟨hb, ht⟩ := mem_filter.mp ha
    exact ⟨b, mem_filter.mpr ⟨mem_Iic.mpr ((mem_rightArc_cut_iff c t b).mp hb), ht⟩, rfl⟩

/-- The height after each position is the original height less the height at the cut. -/
theorem height_cutWord [NeZero n] {u v : Fin n → Bool} (hu : weight u = weight v)
    (c t : Fin n) : height (cutWord c u) (cutWord c v) t =
      height u v (cutPosition c t) - height u v c := by
  unfold height
  rw [prefixCount_cutWord, prefixCount_cutWord]
  rcases lt_or_ge c (cutPosition c t) with h | h
  · have hU := arcCount_of_lt u h
    have hV := arcCount_of_lt v h
    omega
  · have hU := arcCount_of_le u h
    have hV := arcCount_of_le v h
    omega

/-- Original labels equal the labels at the cut plus the original label of its next one. -/
theorem gapIndex_cutWord [NeZero n] [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    (c t : Fin n) : gapIndex w u (cutPosition c t) =
      gapIndex w (cutWord c u) t + (gapIndex w u c + 1) := by
  rw [gapIndex_advance hu, ← prefixCount_cutWord]
  have h (i : Fin w) (k : ℕ) : cycAdd i k = i + Fin.ofNat w k := by
    apply Fin.ext
    simp [cycAdd_val, Fin.add_def, Nat.add_mod_mod]
  have hone : (⟨w - 1, Nat.sub_lt (NeZero.pos w) Nat.zero_lt_one⟩ : Fin w) + 1 = 0 := by
    apply Fin.ext
    simp only [Fin.add_def, Fin.val_one', Fin.val_zero, Nat.add_mod_mod]
    rw [show w - 1 + 1 = w by have := NeZero.pos w; omega, Nat.mod_self]
  nth_rw 2 [gapIndex]
  rw [h, h]
  calc
    _ = (⟨w - 1, Nat.sub_lt (NeZero.pos w) Nat.zero_lt_one⟩ + (1 : Fin w)) +
        (gapIndex w u c + Fin.ofNat w (prefixCount (cutWord c u) t)) := by simp [hone]
    _ = _ := by ac_rfl

end Kawabe.CyclicGapOrder
