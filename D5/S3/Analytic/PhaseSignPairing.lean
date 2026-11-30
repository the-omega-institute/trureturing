/- GID: D5/S3/Analytic/PhaseSignPairing
   generality: G
   mirror-B: D5/B/S3/Analytic/PhaseSignPairing
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: certify finite phase cancellation and the sign-pairing displacement bound -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.PhaseSignPairing

open Real
open scoped BigOperators

noncomputable def retained {I : Type*} [Fintype I] (positive negative : I → ℝ) : ℝ :=
  ∑ i, |positive i - negative i|

/-- Matched samples with equal mass and a common recorded bin cancel in that bin. -/
theorem matched_bin {I J L : Type*} [Fintype I] [Fintype J] [DecidableEq L]
    (pair : I ≃ J) (w : I → ℝ) (v : J → ℝ) (left : I → L) (right : J → L)
    (mass : ∀ i, w i = v (pair i)) (same : ∀ i, left i = right (pair i)) (b : L) :
    (∑ i, if left i = b then w i else 0) = ∑ j, if right j = b then v j else 0 := by
  simpa only [same,mass] using pair.sum_comp (fun j => if right j = b then v j else 0)

/-- A hidden phase shift makes the weighted character sum vanish for every clock-label score. -/
theorem character_cancellation {I L : Type*} [Fintype I] (shift : Equiv.Perm I)
    (label : I → L) (phase : I → ℂ) (score : L → ℂ) {c : ℂ} (hc : c ≠ 1)
    (same : ∀ i, label (shift i) = label i) (factor : ∀ i, phase (shift i) = c * phase i) :
    ∑ i, score (label i)*phase i = 0 := by
  have reindex := Equiv.sum_comp shift (fun i => score (label i)*phase i)
  simp only [same,factor] at reindex
  have fixed : c*(∑ i, score (label i)*phase i) = ∑ i, score (label i)*phase i := by
    rw [Finset.mul_sum]
    convert reindex using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact (mul_eq_zero.mp (show (c-1)*(∑ i, score (label i)*phase i) = 0 by
    rw [sub_mul,one_mul,fixed,sub_self])).resolve_left (sub_ne_zero.mpr hc)

theorem cancel_common_mass {I : Type*} [Fintype I] (common pos neg : I → ℝ) :
    retained (fun i => common i + pos i) (fun i => common i + neg i) = retained pos neg := by
  simp [retained]

theorem residual_mass_bound {I : Type*} [Fintype I] (common pos neg : I → ℝ)
    (hp : ∀ i, 0 ≤ pos i) (hn : ∀ i, 0 ≤ neg i) :
    retained (fun i => common i + pos i) (fun i => common i + neg i) ≤
      (∑ i, pos i)+(∑ i, neg i) := by
  rw [cancel_common_mass,retained,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact (abs_le.mpr ⟨by linarith [hp i],by linarith [hn i]⟩)

/-- Two probability signs, with a mass a and b respectively switching their observed half. -/
theorem binary_retention (a b : ℝ) :
    (|(1-a)-b| + |a-(1-b)|)/2 = |1-a-b| := by
  rw [show a-(1-b) = -((1-a)-b) by ring,abs_neg]
  ring

theorem semicircle_guarantee {a b δ : ℝ} (ha : a ≤ 1 - cos δ) (hb : b ≤ 1 - cos δ) :
    max 0 (2*cos δ-1) ≤ (|(1-a)-b| + |a-(1-b)|)/2 := by
  rw [binary_retention]
  exact max_le (abs_nonneg _) ((show 2*cos δ-1 ≤ 1-a-b by linarith).trans (le_abs_self _))

noncomputable def quantile (p : ℝ) := arccos (1-p)
noncomputable def pairedMass (δ : ℝ) := min 1 (2*(1 - cos δ))

theorem paired_mass_identity (δ : ℝ) : 1-pairedMass δ = max 0 (2*cos δ-1) := by
  unfold pairedMass
  rcases le_total 1 (2*(1 - cos δ)) with h | h
  · rw [min_eq_left h,max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h,max_eq_right (by linarith)]
    ring

private theorem midpoint_cos (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ≤ π / 2) (hs' : s ≤ π / 2) : (cos r+cos s)/2 ≤ cos ((r+s)/2) := by
  rw [cos_add_cos]
  have h := cos_nonneg_of_mem_Icc (show (r+s)/2 ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [pi_pos],by linarith⟩)
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one ((r-s)/2)) h]

theorem quantile_pair_distance {δ p : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ π / 2)
    (hp : 0 ≤ p) (hm : p ≤ pairedMass δ) :
    (quantile p + quantile (pairedMass δ-p))/2 ≤ δ := by
  have m1 : pairedMass δ ≤ 1 := min_le_left _ _
  have m2 : pairedMass δ ≤ 2*(1 - cos δ) := min_le_right _ _
  have r0 := arccos_nonneg (1-p)
  have s0 := arccos_nonneg (1-(pairedMass δ-p))
  have r1 := arccos_le_pi_div_two.mpr (show 0 ≤ 1-p by linarith)
  have s1 := arccos_le_pi_div_two.mpr (show 0 ≤ 1-(pairedMass δ-p) by linarith)
  have h := midpoint_cos _ _ r0 s0 r1 s1
  rw [cos_arccos (by linarith : -1 ≤ 1-p) (by linarith),
    cos_arccos (by linarith : -1 ≤ 1-(pairedMass δ-p)) (by linarith)] at h
  unfold quantile
  apply (strictAntiOn_cos.le_iff_ge ⟨hd,hd'.trans (by linarith [pi_pos])⟩
    ⟨by linarith,by linarith [pi_pos]⟩).mp
  linarith

theorem independent_jitter_guarantee {I : Type*} [Fintype I] (w η : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) {δ : ℝ} (hd : δ ≤ π)
    (bound : ∀ i, |η i| ≤ δ) : cos δ ≤ ∑ i, w i*cos (η i) := by
  calc
    cos δ = ∑ i, w i*cos δ := by rw [← Finset.sum_mul,norm,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [← cos_abs (η i)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hd (bound i)

theorem symmetric_jitter (x δ : ℝ) : (cos (x-δ)+cos (x+δ))/2 = cos δ*cos x := by
  rw [cos_sub,cos_add]
  ring

end D5.S3.Analytic.PhaseSignPairing
