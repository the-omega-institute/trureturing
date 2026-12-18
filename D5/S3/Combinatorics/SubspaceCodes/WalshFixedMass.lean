/- GID: D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/WalshFixedMass
   mirror-E: none(waiver:exact-fixed-mass-walsh-shift-criterion)
   anchors: []
   utility: none
   digest: A box clamp matches the prescribed total and contracts ranked subset sums. -/

import D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
A common-level clamp in a finite box with a prescribed total, and its rank comparisons.

The signed positive-part argument is due to Wenlin Zhang in #41649.
-/

open scoped BigOperators

namespace D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass

open WalshRankBox (clamp)

variable {ι : Type*}

private theorem upper_at_high {m l u h : ℝ} (hm : m ≤ h) :
    max (clamp l u m - h) 0 = max (l - h) 0 := by
  rcases le_total l h with hl | hl
  · unfold clamp
    rw [max_eq_right (sub_nonpos.mpr (max_le hl ((min_le_right _ _).trans hm))),
        max_eq_right (sub_nonpos.mpr hl)]
  · rw [clamp, max_eq_left (((min_le_right _ _).trans hm).trans hl)]

private theorem lower_at_low {m l u h : ℝ} (hm : h ≤ m) (hlu : l ≤ u) :
    max (h - clamp l u m) 0 = max (h - u) 0 := by
  rcases le_total h u with hu | hu
  · unfold clamp
    rw [max_eq_right (sub_nonpos.mpr ((le_min hu hm).trans (le_max_right _ _))),
        max_eq_right (sub_nonpos.mpr hu)]
  · rw [clamp, min_eq_left (hu.trans hm), max_eq_right hlu]

private theorem summed_upper_hinge (U : Finset ι) (l u y : ι → ℝ) (m h : ℝ)
    (hb : ∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i)
    (hsum : (∑ i ∈ U, clamp (l i) (u i) m) ≤ ∑ i ∈ U, y i) :
    (∑ i ∈ U, max (clamp (l i) (u i) m - h) 0) ≤
      ∑ i ∈ U, max (y i - h) 0 := by
  rcases le_total m h with hm | hm
  · exact Finset.sum_le_sum fun i hi => by
      rw [upper_at_high hm]
      exact max_le_max (sub_le_sub_right (hb i hi).1 _) le_rfl
  · -- The signed parts differ by the affine term. The total comparison controls
    -- this term when the lower parts give the coordinatewise bound.
    have hLow : (∑ i ∈ U, max (h - clamp (l i) (u i) m) 0) ≤
        ∑ i ∈ U, max (h - y i) 0 :=
      Finset.sum_le_sum fun i hi => by
        rw [lower_at_low hm ((hb i hi).1.trans (hb i hi).2)]
        exact max_le_max (sub_le_sub_left (hb i hi).2 _) le_rfl
    have ident (z : ι → ℝ) :
        (∑ i ∈ U, max (z i - h) 0) - (∑ i ∈ U, max (h - z i) 0) =
          (∑ i ∈ U, z i) - ∑ _i ∈ U, h := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [neg_sub] using max_zero_sub_max_neg_zero_eq_self (z i - h)
    linarith [ident y, ident (fun i => clamp (l i) (u i) m)]

private theorem exists_cut (U A : Finset ι) (y : ι → ℝ) (hAU : A ⊆ U) :
    ∃ B : Finset ι, B ⊆ U ∧ B.card = A.card ∧
      ∃ h : ℝ, (∀ i ∈ B, h ≤ y i) ∧ (∀ i ∈ U, i ∉ B → y i ≤ h) := by
  classical
  obtain ⟨B, hB, opt⟩ := (U.powersetCard A.card).exists_max_image
    (fun S : Finset ι => ∑ i ∈ S, y i) ⟨A, Finset.mem_powersetCard.mpr ⟨hAU, rfl⟩⟩
  obtain ⟨hBU, hBA⟩ := Finset.mem_powersetCard.mp hB
  have exchange (i j : ι) (hi : i ∈ B) (hj : j ∈ U) (hjB : j ∉ B) :
      y j ≤ y i := by
    have hjE : j ∉ B.erase i := fun hh => hjB (Finset.mem_of_mem_erase hh)
    have hS : insert j (B.erase i) ∈ U.powersetCard A.card := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hj
        · exact hBU (Finset.mem_of_mem_erase hx)
      · rw [Finset.card_insert_of_notMem hjE, Finset.card_erase_of_mem hi, ← hBA]
        have := Finset.card_pos.mpr ⟨i, hi⟩
        omega
    have h := opt _ hS
    rw [Finset.sum_insert hjE, ← Finset.sum_erase_add B y hi] at h
    linarith
  refine ⟨B, hBU, hBA, ?_⟩
  by_cases hOut : (U \ B).Nonempty
  · have hn : ((U \ B).image y).Nonempty := Finset.image_nonempty.mpr hOut
    let h := ((U \ B).image y).max' hn
    obtain ⟨j, hj, hjh⟩ := Finset.mem_image.mp (Finset.max'_mem _ hn)
    refine ⟨h, ?_, ?_⟩
    · intro i hi
      change ((U \ B).image y).max' hn ≤ y i
      rw [← hjh]
      exact exchange i j hi (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
    · intro i hi hiB
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiB⟩, rfl⟩)
  · by_cases hBin : B.Nonempty
    · have hn : (B.image y).Nonempty := Finset.image_nonempty.mpr hBin
      refine ⟨(B.image y).min' hn, ?_, ?_⟩
      · intro i hi
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      · intro i hi hiB
        exact (hOut ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiB⟩⟩).elim
    · refine ⟨0, ?_, ?_⟩
      · intro i hi
        exact (hBin ⟨i, hi⟩).elim
      · intro i hi hiB
        exact (hOut ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiB⟩⟩).elim

private theorem subset_upper (U A : Finset ι) (hAU : A ⊆ U) (l u y : ι → ℝ) (m : ℝ)
    (hb : ∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i)
    (hsum : (∑ i ∈ U, clamp (l i) (u i) m) ≤ ∑ i ∈ U, y i) :
    ∃ B : Finset ι, B ⊆ U ∧ B.card = A.card ∧
      (∑ i ∈ A, clamp (l i) (u i) m) ≤ ∑ i ∈ B, y i := by
  classical
  let x i := clamp (l i) (u i) m
  obtain ⟨B, hBU, hBA, h, hIn, hOut⟩ := exists_cut U A y hAU
  refine ⟨B, hBU, hBA, ?_⟩
  have hA : (∑ i ∈ A, (x i - h)) ≤ ∑ i ∈ U, max (x i - h) 0 := calc
    _ ≤ ∑ i ∈ A, max (x i - h) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAU fun _ _ _ => le_max_right _ _
  have hB : (∑ i ∈ U, max (y i - h) 0) = ∑ i ∈ B, (y i - h) := by
    rw [← Finset.sum_sdiff hBU]
    have hz : (∑ i ∈ U \ B, max (y i - h) 0) = 0 :=
      Finset.sum_eq_zero fun i hi => max_eq_right
        (sub_nonpos.mpr (hOut i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2))
    rw [hz, zero_add]
    exact Finset.sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (hIn i hi))
  have hh : (∑ i ∈ U, max (x i - h) 0) ≤ ∑ i ∈ U, max (y i - h) 0 :=
    summed_upper_hinge U l u y m h hb hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hA hB
  rw [hBA] at hB
  change (∑ i ∈ A, x i) ≤ ∑ i ∈ B, y i
  linarith


/-- Each total comparison is equivalent to its rank comparison for all subsets of the
carrier, including full rank. At equal total both comparisons hold, with possibly different
comparing subsets of the same cardinality. -/
theorem clamp_rank_extrema (U : Finset ι) (l u y : ι → ℝ) (m : ℝ)
    (hb : ∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i) :
    (((∑ i ∈ U, clamp (l i) (u i) m) ≤ ∑ i ∈ U, y i) ↔
      ∀ A ⊆ U, ∃ B ⊆ U, B.card = A.card ∧
        (∑ i ∈ A, clamp (l i) (u i) m) ≤ ∑ i ∈ B, y i) ∧
    (((∑ i ∈ U, y i) ≤ ∑ i ∈ U, clamp (l i) (u i) m) ↔
      ∀ A ⊆ U, ∃ B ⊆ U, B.card = A.card ∧
        (∑ i ∈ B, y i) ≤ ∑ i ∈ A, clamp (l i) (u i) m) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hmass A hAU
    exact subset_upper U A hAU l u y m hb hmass
  · intro h
    obtain ⟨B, hBU, hcard, hsum⟩ := h U Subset.rfl
    rwa [Finset.eq_of_subset_of_card_le hBU hcard.ge] at hsum
  · intro hmass A hAU
    have flip (i : ι) (hi : i ∈ U) :
        clamp (-u i) (-l i) (-m) = -clamp (l i) (u i) m := by
      have hlu := (hb i hi).1.trans (hb i hi).2
      rcases le_total m (l i) with hl | hl
      · simp [clamp, min_eq_right (hl.trans hlu), max_eq_left hl,
          min_eq_left (neg_le_neg hl), max_eq_right (neg_le_neg hlu)]
      · rcases le_total m (u i) with hu | hu
        · simp [clamp, min_eq_right hu, max_eq_right hl,
            min_eq_right (neg_le_neg hl), max_eq_right (neg_le_neg hu)]
        · simp [clamp, min_eq_left hu, max_eq_right hlu,
            min_eq_right (neg_le_neg hl), max_eq_left (neg_le_neg hu)]
    have sum_flip (V : Finset ι) (hVU : V ⊆ U) :
        (∑ i ∈ V, clamp (-u i) (-l i) (-m)) = -(∑ i ∈ V, clamp (l i) (u i) m) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => flip i (hVU hi)
    have hmass' : (∑ i ∈ U, clamp (-u i) (-l i) (-m)) ≤ ∑ i ∈ U, -y i := by
      rw [sum_flip U (fun _ hi => hi), Finset.sum_neg_distrib]
      exact neg_le_neg hmass
    obtain ⟨B, hB, hcard, hsum⟩ := subset_upper U A hAU (fun i => -u i) (fun i => -l i)
      (fun i => -y i) (-m) (fun i hi => ⟨neg_le_neg (hb i hi).2, neg_le_neg (hb i hi).1⟩) hmass'
    have hsum' : (∑ i ∈ A, clamp (-u i) (-l i) (-m)) ≤ ∑ i ∈ B, -y i := hsum
    rw [sum_flip A hAU, Finset.sum_neg_distrib, neg_le_neg_iff] at hsum'
    exact ⟨B, hB, hcard, hsum'⟩
  · intro h
    obtain ⟨B, hBU, hcard, hsum⟩ := h U Subset.rfl
    rwa [Finset.eq_of_subset_of_card_le hBU hcard.ge] at hsum

/-- A common clamp level realizes the prescribed total with all coordinates in their
intervals exactly when the box is consistent and the total lies between the endpoint sums. -/
theorem exists_mass_clamp (U : Finset ι) (l u : ι → ℝ) (S : ℝ) :
    ((∀ i ∈ U, l i ≤ u i) ∧ (∑ i ∈ U, l i) ≤ S ∧ S ≤ ∑ i ∈ U, u i) ↔
      ∃ m : ℝ, (∑ i ∈ U, clamp (l i) (u i) m) = S ∧
        ∀ i ∈ U, l i ≤ clamp (l i) (u i) m ∧ clamp (l i) (u i) m ≤ u i := by
  refine ⟨?_, ?_⟩
  swap
  · rintro ⟨m, hm, hmem⟩
    refine ⟨fun i hi => (hmem i hi).1.trans (hmem i hi).2, ?_, ?_⟩
    · rw [← hm]
      exact Finset.sum_le_sum fun i hi => (hmem i hi).1
    · rw [← hm]
      exact Finset.sum_le_sum fun i hi => (hmem i hi).2
  rintro ⟨hbox, hlo, hhi⟩
  suffices ∃ m : ℝ, (∑ i ∈ U, clamp (l i) (u i) m) = S by
    obtain ⟨m, hm⟩ := this
    exact ⟨m, hm, fun i hi => (Set.projIcc (l i) (u i) (hbox i hi) m).property⟩
  classical
  by_cases hU : U.Nonempty
  · have hl : (U.image l).Nonempty := Finset.image_nonempty.mpr hU
    have hu : (U.image u).Nonempty := Finset.image_nonempty.mpr hU
    let a := (U.image l).min' hl
    let b := (U.image u).max' hu
    have ha (i : ι) (hi : i ∈ U) : a ≤ l i :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have hb (i : ι) (hi : i ∈ U) : u i ≤ b :=
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    obtain ⟨j, hj⟩ := hU
    let f : ℝ → ℝ := fun m => ∑ i ∈ U, clamp (l i) (u i) m
    have hf : Continuous f := continuous_finsetSum U fun i _ => by
      unfold clamp
      exact continuous_const.max (continuous_const.min continuous_id)
    have hfa : f a = ∑ i ∈ U, l i :=
      Finset.sum_congr rfl fun i hi => max_eq_left ((min_le_right _ _).trans (ha i hi))
    have hfb : f b = ∑ i ∈ U, u i :=
      Finset.sum_congr rfl fun i hi => by
        rw [clamp, min_eq_left (hb i hi), max_eq_right (hbox i hi)]
    have hS : S ∈ Set.Icc (f a) (f b) := ⟨hfa ▸ hlo, hfb ▸ hhi⟩
    obtain ⟨m, _, hm⟩ := intermediate_value_Icc
      ((ha j hj).trans ((hbox j hj).trans (hb j hj))) hf.continuousOn hS
    exact ⟨m, hm⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hU
    exact ⟨0, by simp [he] at hlo hhi ⊢; linarith⟩

end D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass
