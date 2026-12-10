/- GID: D5/S3/Quantum/Walks/VirenP8/Support
   generality: I
   mirror-B: D5/B/S3/Quantum/Walks/VirenP8/Support
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential]
   utility: none
   digest: At most sixteen positive times suffice for uniform average mixing on the eight-vertex path. -/

import D5.S3.Quantum.Walks.VirenP8.Certificate

set_option autoImplicit false

namespace D5.S3.Quantum.Walks.VirenP8.Support

open Matrix Finset Certificate ExponentialBounds
open scoped BigOperators

/-- The finite minimum of the boundary functions attains zero on the interval. -/
private theorem first_boundary {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) (a b : ℝ) (hab : a ≤ b)
    (ha : ∀ j, 0 < f j a) (hb : ∃ j, f j b ≤ 0) :
    ∃ z ∈ Set.Icc a b, (∀ j, 0 ≤ f j z) ∧ ∃ j, f j z = 0 := by
  classical
  let s : Finset ι := univ
  have hne : s.Nonempty := univ_nonempty
  let g : ℝ → ℝ := fun x => s.inf' hne (fun j => f j x)
  have hgc : Continuous g := Continuous.finset_inf'_apply hne fun i _ => hf i
  have hga : 0 ≤ g a := by
    dsimp [g]
    exact (Finset.le_inf'_iff _ _).2 (fun i _ => (ha i).le)
  obtain ⟨i, hi⟩ := hb
  have hgb : g b ≤ 0 := (Finset.inf'_le _ (mem_univ i)).trans hi
  obtain ⟨z, hz, hzg⟩ := intermediate_value_Icc hab hgc.neg.continuousOn
    (show 0 ∈ Set.Icc (-g a) (-g b) from ⟨by linarith, by linarith⟩)
  have h : g z = 0 := by change -g z = 0 at hzg; linarith
  refine ⟨z,hz,?_,?_⟩
  · intro j
    rw [← h]
    exact Finset.inf'_le _ (mem_univ j)
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hne (fun j => f j z)
    exact ⟨j, he.symm.trans h⟩

private theorem boundary_weights (w ξ : Fin 17 → ℝ)
    (hw0 : 0 < w 0) (hw : ∑ j, w j = 1) (hξ : ∑ j, ξ j = 1)
    (h : ∀ j : Fin 16, 0 ≤ w j.succ * ξ 0 - w 0 * ξ j.succ)
    (hz : ∃ j : Fin 16, w j.succ * ξ 0 - w 0 * ξ j.succ = 0) :
    ∃ a : ℝ, 0 < a ∧ a * ξ 0 = w 0 ∧
      (∀ j : Fin 16, 0 ≤ w j.succ - a * ξ j.succ) ∧
      (∃ j : Fin 16, w j.succ - a * ξ j.succ = 0) ∧
      a + ∑ j : Fin 16, (w j.succ - a * ξ j.succ) = 1 := by
  rw [Fin.sum_univ_succ] at hw hξ
  have hs := Finset.sum_nonneg (s := (univ : Finset (Fin 16))) (fun j _ => h j)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  have hξ0 : 0 < ξ 0 := by
    have hsw : (∑ j : Fin 16, w j.succ) = 1 - w 0 := by linarith
    have hsξ : (∑ j : Fin 16, ξ j.succ) = 1 - ξ 0 := by linarith
    rw [hsw, hsξ] at hs
    nlinarith
  let a := w 0 / ξ 0
  have ha : 0 < a := div_pos hw0 hξ0
  have hae : a * ξ 0 = w 0 := div_mul_cancel₀ _ hξ0.ne'
  have hh (j : Fin 16) :
      (w j.succ - a * ξ j.succ) * ξ 0 = w j.succ * ξ 0 - w 0 * ξ j.succ := by
    calc
      _ = w j.succ * ξ 0 - (a * ξ 0) * ξ j.succ := by ring
      _ = _ := by rw [hae]
  refine ⟨a,ha,hae,?_,?_,?_⟩
  · intro j
    exact nonneg_of_mul_nonneg_left ((hh j).symm ▸ h j) hξ0
  · obtain ⟨j,hj⟩ := hz
    exact ⟨j, (mul_eq_zero.mp ((hh j).trans hj)).resolve_right hξ0.ne'⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsξ : (∑ j : Fin 16, ξ j.succ) = 1 - ξ 0 := by linarith
    rw [hsξ]
    nlinarith

private theorem replace_sample (w ξ : Fin 17 → ℝ) (X : Fin 17 → ℝ) (a : ℝ)
    (hae : a * ξ 0 = w 0) (x : ℝ) (hx : x = ∑ j, ξ j * X j) :
    a*x + ∑ j : Fin 16, (w j.succ - a * ξ j.succ) * X j.succ
      = ∑ j, w j * X j := by
  have hξ := Fin.sum_univ_succ (fun j : Fin 17 => ξ j * X j)
  have hw := Fin.sum_univ_succ (fun j : Fin 17 => w j * X j)
  rw [hx, hξ, hw]
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
  have he : a * (ξ 0 * X 0) = w 0 * X 0 := by rw [← mul_assoc, hae]
  rw [he]
  ring

private theorem sample_order : sampleTime (0 : Fin 17) ≤ sampleTime 1 := by
  unfold sampleTime
  rw [show timeNumerator (0 : Fin 17) = 77 by decide,
    show timeNumerator (1 : Fin 17) = 214 by decide]
  norm_num

private theorem column_continuous (r : Fin 17) : Continuous fun t => column t r := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simpa [column] using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
  · exact Physical.mix_cont _ _

/-- The coordinates relative to the exact invertible sample matrix vary continuously.
Moving the first sample towards the second reaches a boundary with a vanishing weight. -/
private theorem compressed_coordinates :
    ∃ (t w : Fin 17 → ℝ), (∀ i, 0 < t i) ∧ (∀ i, 0 ≤ w i) ∧
      (∃ i, w i = 0) ∧ (∑ i, w i) = 1 ∧
      ∀ r, (∑ i, w i * column (t i) r) = target r := by
  obtain ⟨w, hw, hwB, _⟩ := positive_starting_weights
  obtain ⟨B, hB⟩ := exactB_isUnit
  let ξ (t : ℝ) : Fin 17 → ℝ := (↑B⁻¹ : RM 17) *ᵥ column t
  have hξ (t : ℝ) : exactB *ᵥ ξ t = column t := by
    rw [← hB]
    simp [ξ, mulVec_mulVec]
  have hsum (v : Fin 17 → ℝ) : (exactB *ᵥ v) 0 = ∑ i, v i := by
    simp [exactB, column, Matrix.mulVec, dotProduct]
  have hnorm : (∑ i, w i) = 1 := by
    rw [← hsum, hwB]
    simp [target]
  have hξnorm (t : ℝ) : (∑ i, ξ t i) = 1 := by
    rw [← hsum, hξ]
    simp [column]
  have hξcont (i : Fin 17) : Continuous fun t => ξ t i := by
    unfold ξ Matrix.mulVec dotProduct
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (column_continuous j)
  have hξsample (j : Fin 17) : ξ (sampleTime j) = fun i => if i = j then 1 else 0 := by
    let e : Fin 17 → ℝ := fun i => if i = j then 1 else 0
    have he : exactB *ᵥ e = column (sampleTime j) := by
      ext r
      simp [exactB, e, Matrix.mulVec, dotProduct, mul_ite]
    change ξ (sampleTime j) = e
    unfold ξ
    rw [← he, ← hB]
    simp [mulVec_mulVec]
  let f (j : Fin 16) (t : ℝ) := w j.succ * ξ t 0 - w 0 * ξ t j.succ
  have hf (j : Fin 16) : Continuous (f j) :=
    (continuous_const.mul (hξcont 0)).sub (continuous_const.mul (hξcont j.succ))
  have hf0 (j : Fin 16) : 0 < f j (sampleTime 0) := by
    simpa [f, hξsample, Fin.succ_ne_zero] using hw j.succ
  have hf1 : ∃ j : Fin 16, f j (sampleTime 1) ≤ 0 := by
    refine ⟨0, ?_⟩
    norm_num [f, hξsample, show (0 : Fin 16).succ = (1 : Fin 17) by decide]
    exact (hw 0).le
  obtain ⟨z, hz, hfz, hfzero⟩ :=
    first_boundary f hf (sampleTime 0) (sampleTime 1) sample_order hf0 hf1
  obtain ⟨a, ha, hae, hb, ⟨j, hj⟩, hs⟩ :=
    boundary_weights w (ξ z) (hw 0) hnorm (hξnorm z) hfz hfzero
  let times : Fin 17 → ℝ := Fin.cases z (fun i => sampleTime i.succ)
  let weights : Fin 17 → ℝ := Fin.cases a (fun i => w i.succ - a * ξ z i.succ)
  refine ⟨times, weights, ?_, ?_, ⟨j.succ, hj⟩, ?_, ?_⟩
  · exact Fin.cases ((sampleTime_pos 0).trans_le hz.1) fun i => sampleTime_pos i.succ
  · exact Fin.cases ha.le hb
  · rwa [Fin.sum_univ_succ]
  · intro r
    have hconv : column z r = ∑ i, ξ z i * column (sampleTime i) r := by
      simpa [exactB, Matrix.mulVec, dotProduct, mul_comm] using (congrFun (hξ z) r).symm
    have htarget : (∑ i, w i * column (sampleTime i) r) = target r := by
      simpa [exactB, Matrix.mulVec, dotProduct, mul_comm] using congrFun hwB r
    rw [Fin.sum_univ_succ]
    exact (replace_sample w (ξ z) (fun i => column (sampleTime i) r)
      a hae (column z r) hconv).trans htarget

/-- The eight-vertex path has a law on at most sixteen distinct positive times
whose averaged continuous-time quantum mixing matrix is uniform entrywise. -/
theorem result :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.Nonempty ∧ s.card ≤ 16 ∧
      (∀ t ∈ s, 0 < t ∧ 0 < w t) ∧ (∑ t ∈ s, w t) = 1 ∧
      ∀ u v : Fin 8, (∑ t ∈ s, w t *
        Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • Physical.adjacency) u v)) =
          1 / 8 := by
  classical
  obtain ⟨t, w, ht, hw, ⟨j, hj⟩, hnorm, hc⟩ := compressed_coordinates
  let positive : Finset (Fin 17) := univ.filter fun i => 0 < w i
  let support := positive.image t
  let weight (x : ℝ) := ∑ i ∈ positive.filter (t · = x), w i
  have hcard : support.card ≤ 16 := by
    have hsub : positive ⊆ univ.erase j := by
      intro i hi
      refine mem_erase.mpr ⟨?_, mem_univ i⟩
      rintro rfl
      exact (mem_filter.mp hi).2.ne' hj
    exact card_image_le.trans ((card_le_card hsub).trans (by simp [card_erase_of_mem]))
  have hmerge (g : ℝ → ℝ) :
      (∑ x ∈ support, weight x * g x) = ∑ i, w i * g (t i) := by
    calc
      _ = ∑ x ∈ support, ∑ i ∈ positive.filter (t · = x), w i * g (t i) := by
        refine sum_congr rfl fun x _ => ?_
        change (∑ i ∈ positive.filter (t · = x), w i) * g x = _
        rw [sum_mul]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = ∑ i ∈ positive, w i * g (t i) :=
        sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem t hi) _
      _ = _ := sum_subset (subset_univ _) (fun i _ hi => by
        have hz : w i = 0 := le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr
          ⟨mem_univ i, h⟩)) (hw i)
        simp [hz])
  have hs : (∑ x ∈ support, weight x) = 1 := by
    simpa using (hmerge (fun _ => 1)).trans (by simpa using hnorm)
  have hne : support.Nonempty := by
    by_contra! he
    simp [he] at hs
  refine ⟨support, weight, hne, hcard, ?_, hs, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    refine ⟨ht i, (mem_filter.mp hi).2.trans_le ?_⟩
    exact single_le_sum (fun k _ => hw k) (mem_filter.mpr ⟨hi, rfl⟩)
  · change ∀ u v : Fin 8, (∑ t ∈ support, weight t * Physical.mixingMatrix t u v) = 1 / 8
    apply Physical.weighted_recover support id weight hs
    intro k
    rw [show (∑ i ∈ support, weight i * Physical.mixingMatrix (id i)
      (Physical.coord k).1 (Physical.coord k).2) =
      ∑ i ∈ support, weight i * Physical.mixingMatrix i (Physical.coord k).1
        (Physical.coord k).2 from rfl, hmerge]
    simpa [column, target, Fin.succ_ne_zero] using hc k.succ

end D5.S3.Quantum.Walks.VirenP8.Support
