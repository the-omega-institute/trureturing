/- GID: D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/WalshFixedMass
   mirror-E: none(waiver:exact-fixed-mass-walsh-shift-criterion)
   anchors: []
   utility: none
   digest: Exact Walsh shift feasibility under prescribed total and weight repair radius. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass

variable {ι : Type*} [DecidableEq ι]

def clamp (m l u : ℝ) : ℝ := max l (min m u)

theorem clamp_mem (m : ℝ) {l u : ℝ} (h : l ≤ u) :
    l ≤ clamp m l u ∧ clamp m l u ≤ u :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

private theorem upper_at_high {m l u h : ℝ} (hm : m ≤ h) :
    max (clamp m l u - h) 0 = max (l - h) 0 := by
  rcases le_total l h with hl | hl
  · unfold clamp
    rw [max_eq_right (sub_nonpos.mpr (max_le hl ((min_le_left _ _).trans hm))),
        max_eq_right (sub_nonpos.mpr hl)]
  · rw [clamp, max_eq_left (((min_le_left _ _).trans hm).trans hl)]

private theorem lower_at_low {m l u h : ℝ} (hm : h ≤ m) (hlu : l ≤ u) :
    max (h - clamp m l u) 0 = max (h - u) 0 := by
  rcases le_total h u with hu | hu
  · unfold clamp
    rw [max_eq_right (sub_nonpos.mpr ((le_min hm hu).trans (le_max_right _ _))),
        max_eq_right (sub_nonpos.mpr hu)]
  · rw [clamp, min_eq_right (hu.trans hm), max_eq_right hlu]

private theorem hinge_balance (v h : ℝ) :
    max (v - h) 0 - max (h - v) 0 = v - h := by
  rcases le_total h v with hv | hv
  · rw [max_eq_left (sub_nonneg.mpr hv), max_eq_right (sub_nonpos.mpr hv), sub_zero]
  · rw [max_eq_right (sub_nonpos.mpr hv), max_eq_left (sub_nonneg.mpr hv)]
    linarith

omit [DecidableEq ι] in
theorem summed_upper_hinge (U : Finset ι) (l u y : ι → ℝ) (m h : ℝ)
    (hb : ∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i)
    (hsum : (∑ i ∈ U, clamp m (l i) (u i)) = ∑ i ∈ U, y i) :
    (∑ i ∈ U, max (clamp m (l i) (u i) - h) 0) ≤
      ∑ i ∈ U, max (y i - h) 0 := by
  rcases le_total m h with hm | hm
  · exact Finset.sum_le_sum fun i hi => by
      rw [upper_at_high hm]
      exact max_le_max (sub_le_sub_right (hb i hi).1 _) le_rfl
  · have hLow : (∑ i ∈ U, max (h - clamp m (l i) (u i)) 0) ≤
        ∑ i ∈ U, max (h - y i) 0 :=
      Finset.sum_le_sum fun i hi => by
        rw [lower_at_low hm ((hb i hi).1.trans (hb i hi).2)]
        exact max_le_max (sub_le_sub_left (hb i hi).2 _) le_rfl
    have ident (z : ι → ℝ) :
        (∑ i ∈ U, max (z i - h) 0) - (∑ i ∈ U, max (h - z i) 0) =
          (∑ i ∈ U, z i) - ∑ _i ∈ U, h := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hinge_balance (z i) h
    linarith [ident y, ident (fun i => clamp m (l i) (u i))]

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

theorem subset_upper (U A : Finset ι) (hAU : A ⊆ U) (l u y : ι → ℝ) (m : ℝ)
    (hb : ∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i)
    (hsum : (∑ i ∈ U, clamp m (l i) (u i)) = ∑ i ∈ U, y i) :
    ∃ B : Finset ι, B ⊆ U ∧ B.card = A.card ∧
      (∑ i ∈ A, clamp m (l i) (u i)) ≤ ∑ i ∈ B, y i := by
  let x i := clamp m (l i) (u i)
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

theorem subset_lower (U A : Finset ι) (hAU : A ⊆ U) (l u y : ι → ℝ) (m : ℝ)
    (hb : ∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i)
    (hsum : (∑ i ∈ U, clamp m (l i) (u i)) = ∑ i ∈ U, y i) :
    ∃ B : Finset ι, B ⊆ U ∧ B.card = A.card ∧
      (∑ i ∈ B, y i) ≤ ∑ i ∈ A, clamp m (l i) (u i) := by
  have hDU : U \ A ⊆ U := fun _ h => (Finset.mem_sdiff.mp h).1
  obtain ⟨D, hD, hcard, hsum_le⟩ := subset_upper U (U \ A) hDU l u y m hb hsum
  refine ⟨U \ D, fun _ h => (Finset.mem_sdiff.mp h).1, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hD, hcard, Finset.card_sdiff_of_subset hAU]
    have := Finset.card_le_card hAU
    omega
  · linarith [Finset.sum_sdiff (f := y) hD,
        Finset.sum_sdiff (f := fun i => clamp m (l i) (u i)) hAU]

omit [DecidableEq ι] in
theorem exists_mass_clamp (U : Finset ι) (l u : ι → ℝ) (S : ℝ)
    (hbox : ∀ i ∈ U, l i ≤ u i)
    (hlo : (∑ i ∈ U, l i) ≤ S) (hhi : S ≤ ∑ i ∈ U, u i) :
    ∃ m : ℝ, (∑ i ∈ U, clamp m (l i) (u i)) = S := by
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
    let f : ℝ → ℝ := fun m => ∑ i ∈ U, clamp m (l i) (u i)
    have hf : Continuous f := continuous_finsetSum U fun i _ => by
      unfold clamp
      exact continuous_const.max (continuous_id.min continuous_const)
    have hfa : f a = ∑ i ∈ U, l i :=
      Finset.sum_congr rfl fun i hi => max_eq_left ((min_le_left _ _).trans (ha i hi))
    have hfb : f b = ∑ i ∈ U, u i :=
      Finset.sum_congr rfl fun i hi => by
        rw [clamp, min_eq_right (hb i hi), max_eq_right (hbox i hi)]
    have hS : S ∈ Set.Icc (f a) (f b) := ⟨hfa ▸ hlo, hfb ▸ hhi⟩
    obtain ⟨m, _, hm⟩ := intermediate_value_Icc
      ((ha j hj).trans ((hbox j hj).trans (hb j hj))) hf.continuousOn hS
    exact ⟨m, hm⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hU
    exact ⟨0, by simp [he] at hlo hhi ⊢; linarith⟩

/-- The two Walsh inequalities on every rank-k subset encode the entire shift window. -/
def shiftFeasible (U : Finset ι) (k : ℕ) (S a t : ℝ) (w : ι → ℝ) : Prop :=
  ∀ A : Finset ι, A ⊆ U → A.card = k →
    S - a - 2 * (∑ i ∈ A, w i) ≤ t ∧ t ≤ S + a - 2 * (∑ i ∈ A, w i)

theorem shiftFeasible_clamp (U : Finset ι) (k : ℕ) (l u y : ι → ℝ) (m S a t : ℝ)
    (hb : ∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i)
    (hx : (∑ i ∈ U, clamp m (l i) (u i)) = S) (hy : (∑ i ∈ U, y i) = S)
    (ht : shiftFeasible U k S a t y) :
    shiftFeasible U k S a t (fun i => clamp m (l i) (u i)) := by
  intro A hAU hk
  obtain ⟨B, hB, hBA, h_le⟩ := subset_lower U A hAU l u y m hb (hx.trans hy.symm)
  obtain ⟨D, hD, hDA, h_ge⟩ := subset_upper U A hAU l u y m hb (hx.trans hy.symm)
  exact ⟨by linarith [(ht B hB (hBA.trans hk)).1],
    by linarith [(ht D hD (hDA.trans hk)).2]⟩

/-- A single box-feasible vector realizes all shifts realized by any same-mass competitor. -/
theorem exact_fixed_mass_window (U : Finset ι) (l u : ι → ℝ) (S : ℝ)
    (hbox : ∀ i ∈ U, l i ≤ u i)
    (hlo : (∑ i ∈ U, l i) ≤ S) (hhi : S ≤ ∑ i ∈ U, u i) :
    ∃ m : ℝ, (∑ i ∈ U, clamp m (l i) (u i)) = S ∧
      ∀ k a t, shiftFeasible U k S a t (fun i => clamp m (l i) (u i)) ↔
        ∃ y : ι → ℝ, (∀ i ∈ U, l i ≤ y i ∧ y i ≤ u i) ∧
          (∑ i ∈ U, y i) = S ∧ shiftFeasible U k S a t y := by
  obtain ⟨m, hm⟩ := exists_mass_clamp U l u S hbox hlo hhi
  refine ⟨m, hm, fun k a t => ⟨?_, ?_⟩⟩
  · intro h
    exact ⟨_, (fun i hi => clamp_mem m (hbox i hi)), hm, h⟩
  · rintro ⟨y, hb, hy, ht⟩
    exact shiftFeasible_clamp U k l u y m S a t hb hm hy ht

omit [DecidableEq ι] in
/-- The shift-window inequalities are exactly the central Walsh plateau
    for the signs positive on (A) and negative on its complement in (U). -/
theorem shiftFeasible_iff_abs (U : Finset ι) (k : ℕ) (S a t : ℝ) (w : ι → ℝ) :
    shiftFeasible U k S a t w ↔
      ∀ A : Finset ι, A ⊆ U → A.card = k →
        |t - S + (∑ i ∈ A, 2 * w i)| ≤ a := by
  constructor <;> intro hh A hA hk
  · obtain ⟨h₁, h₂⟩ := hh A hA hk
    rw [← Finset.mul_sum, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hhA := hh A hA hk
    rw [← Finset.mul_sum, abs_le] at hhA
    exact ⟨by linarith [hhA.1], by linarith [hhA.2]⟩

omit [DecidableEq ι] in
/-- Retain the floor and total and admit exactly the shifts attainable by
    some (L∞)-bounded weight repair. The same output works for all ranks
    and shifts, rather than depending on the candidate or the requested shift. -/
theorem exact_fixed_mass_radius (U : Finset ι) (w : ι → ℝ) (S a r : ℝ)
    (hr : 0 ≤ r) (hf : ∀ i ∈ U, a ≤ w i + r)
    (hlo : (∑ i ∈ U, max a (w i - r)) ≤ S)
    (hhi : S ≤ ∑ i ∈ U, (w i + r)) :
    ∃ x : ι → ℝ, (∑ i ∈ U, x i) = S ∧
      (∀ i ∈ U, a ≤ x i ∧ |x i - w i| ≤ r) ∧
      ∀ k t,
        (∀ A : Finset ι, A ⊆ U → A.card = k →
          |t - S + (∑ i ∈ A, 2 * x i)| ≤ a) ↔
        ∃ y : ι → ℝ, (∑ i ∈ U, y i) = S ∧
          (∀ i ∈ U, a ≤ y i ∧ |y i - w i| ≤ r) ∧
          (∀ A : Finset ι, A ⊆ U → A.card = k →
            |t - S + (∑ i ∈ A, 2 * y i)| ≤ a) := by
  classical
  let l i := max a (w i - r)
  let u i := w i + r
  have hbox : ∀ i ∈ U, l i ≤ u i := fun i hi => max_le (hf i hi) (by dsimp [u]; linarith)
  have repair (y : ι → ℝ) (i : ι) :
      (l i ≤ y i ∧ y i ≤ u i) ↔ a ≤ y i ∧ |y i - w i| ≤ r := by
    dsimp [l, u]
    rw [max_le_iff, abs_le]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨h₁, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨h₁, by linarith⟩, by linarith⟩
  obtain ⟨m, hm, hcut⟩ := exact_fixed_mass_window U l u S hbox hlo hhi
  let x i := clamp m (l i) (u i)
  have hx i hi := (repair x i).mp (clamp_mem m (hbox i hi))
  refine ⟨x, hm, hx, fun k t => ⟨?_, ?_⟩⟩
  · intro h
    exact ⟨x, hm, hx, h⟩
  · rintro ⟨y, hy, hyr, hya⟩
    apply (shiftFeasible_iff_abs U k S a t x).mp
    apply (hcut k a t).mpr
    exact ⟨y, (fun i hi => (repair y i).mpr (hyr i hi)), hy,
      (shiftFeasible_iff_abs U k S a t y).mpr hya⟩

end D5.S3.Combinatorics.SubspaceCodes.WalshFixedMass

