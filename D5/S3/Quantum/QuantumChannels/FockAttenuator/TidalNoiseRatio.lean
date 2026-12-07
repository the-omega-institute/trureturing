/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: []
   utility: none
   digest: The exact thermal ratio attains its unique positive maximum at the unique stationary root in (1,2). -/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

open Set

namespace D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio

noncomputable section

def ratio (x : ℝ) : ℝ := x ^ 2 / (Real.exp x - 1)

private def balance (x : ℝ) : ℝ := 2 * (1 - Real.exp (-x)) - x

private theorem balance_hasDerivAt (x : ℝ) :
    HasDerivAt balance (2 * Real.exp (-x) - 1) x := by
  have hExp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  convert (((hasDerivAt_const x (1 : ℝ)).sub hExp).const_mul 2).sub (hasDerivAt_id x) using 1
  · funext y
    simp [balance]
  · ring

private theorem balance_continuous : Continuous balance :=
  continuous_iff_continuousAt.mpr fun x => (balance_hasDerivAt x).continuousAt

private theorem balance_pos_of_le_one {x : ℝ} (hx : 0 < x) (hOne : x ≤ 1) :
    0 < balance x := by
  have hInv : (Real.exp x)⁻¹ < (x + 1)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos x) (by linarith : 0 < x + 1)).2
      (Real.add_one_lt_exp hx.ne')
  have hProduct : (Real.exp x)⁻¹ * (x + 1) < 1 := by
    have h := mul_lt_mul_of_pos_right hInv (by linarith : 0 < x + 1)
    rw [inv_mul_cancel₀ (by linarith : x + 1 ≠ 0)] at h
    exact h
  have hSquare : x ^ 2 ≤ x := by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hOne)]
  unfold balance
  rw [Real.exp_neg]
  by_contra! h
  have hNonpos := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ x + 1)
  nlinarith only [hSquare, hProduct, hNonpos]

private theorem balance_strictAnti : StrictAntiOn balance (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1) balance_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  change 1 < x at hx
  have hExp : 2 < Real.exp x := by
    have h := Real.add_one_lt_exp (show x ≠ 0 by linarith)
    linarith
  have hInv : (Real.exp x)⁻¹ < (2 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos x) (by norm_num : 0 < (2 : ℝ))).2 hExp
  rw [(balance_hasDerivAt x).deriv, Real.exp_neg]
  linarith

private theorem balance_stationary_root :
    ∃ r ∈ Ioo (1 : ℝ) 2, balance r = 0 := by
  have hOne : 0 < balance 1 := balance_pos_of_le_one (by norm_num) le_rfl
  have hTwo : balance 2 < 0 := by
    unfold balance
    linarith [Real.exp_pos (-(2 : ℝ))]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
    balance_continuous.continuousOn (show (0 : ℝ) ∈ Icc (balance 2) (balance 1)
      from ⟨hTwo.le, hOne.le⟩)
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩, hr0⟩

private theorem balance_pos_before {r x : ℝ} (hr : 1 < r) (hr0 : balance r = 0)
    (hx : 0 < x) (hxr : x < r) :
    0 < balance x := by
  by_cases h : x ≤ 1
  · exact balance_pos_of_le_one hx h
  · rw [← hr0]
    exact balance_strictAnti (le_of_not_ge h) hr.le hxr

private theorem balance_neg_after {r x : ℝ} (hr : 1 < r) (hr0 : balance r = 0)
    (hxr : r < x) :
    balance x < 0 := by
  rw [← hr0]
  exact balance_strictAnti hr.le (hr.trans hxr).le hxr

private theorem ratio_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt ratio
      (x * Real.exp x * balance x / (Real.exp x - 1) ^ 2) x := by
  have hExp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hDenom : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr hExp.ne'
  have hPow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have h := hPow.div ((Real.hasDerivAt_exp x).sub_const 1) hDenom
  convert h using 1
  · rfl
  · unfold balance
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos x).ne', hDenom]

private theorem ratio_continuousOn : ContinuousOn ratio (Ioi 0) :=
  fun _ hx => (ratio_hasDerivAt hx).continuousAt.continuousWithinAt

private theorem ratio_lt_at_root {r x : ℝ} (hr : 1 < r) (hr0 : balance r = 0)
    (hx : 0 < x) (hne : x ≠ r) :
    ratio x < ratio r := by
  have hrPos : 0 < r := by linarith
  rcases hne.lt_or_gt with hxr | hrx
  · have hSubset : Icc x r ⊆ Ioi 0 := fun _ hy => hx.trans_le hy.1
    have hm : StrictMonoOn ratio (Icc x r) :=
      strictMonoOn_of_deriv_pos (convex_Icc x r) (ratio_continuousOn.mono hSubset) <| by
        intro y hy
        rw [interior_Icc] at hy
        have hyPos := hx.trans hy.1
        rw [(ratio_hasDerivAt hyPos).deriv]
        exact div_pos (mul_pos (mul_pos hyPos (Real.exp_pos _))
          (balance_pos_before hr hr0 hyPos hy.2))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hyPos).ne'))
    exact hm ⟨le_rfl, hxr.le⟩ ⟨hxr.le, le_rfl⟩ hxr
  · have hSubset : Icc r x ⊆ Ioi 0 := fun _ hy => hrPos.trans_le hy.1
    have hm : StrictAntiOn ratio (Icc r x) :=
      strictAntiOn_of_deriv_neg (convex_Icc r x) (ratio_continuousOn.mono hSubset) <| by
        intro y hy
        rw [interior_Icc] at hy
        have hyPos := hrPos.trans hy.1
        rw [(ratio_hasDerivAt hyPos).deriv]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos hyPos (Real.exp_pos _))
            (balance_neg_after hr hr0 hy.1))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hyPos).ne'))
    exact hm ⟨le_rfl, hrx.le⟩ ⟨hrx.le, le_rfl⟩ hrx

/-- The thermal ratio has a unique positive maximizer at the unique positive balance root. -/
theorem classification :
    ∃ r ∈ Ioo (1 : ℝ) 2,
      (∀ x > 0, 2 * (1 - Real.exp (-x)) = x ↔ x = r) ∧
      (∀ x > 0, ratio x ≤ ratio r ∧ (ratio x = ratio r ↔ x = r)) := by
  obtain ⟨r, hr, hr0⟩ := balance_stationary_root
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx
    rw [← sub_eq_zero]
    change balance x = 0 ↔ x = r
    refine ⟨fun hz => ?_, fun h => h ▸ hr0⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxr | hrx
    · exact (balance_pos_before hr.1 hr0 hx hxr).ne' hz
    · exact (balance_neg_after hr.1 hr0 hrx).ne hz
  · intro x hx
    by_cases h : x = r
    · subst x
      simp
    · have hLt := ratio_lt_at_root hr.1 hr0 hx h
      exact ⟨hLt.le, iff_of_false hLt.ne h⟩

end

end D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio
