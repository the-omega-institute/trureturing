/- GID: D5/S3/Analytic/Fourier/CauchyWindowHingeEntropy
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyWindowHingeEntropy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weighted chord defect of the Cauchy-window hinge is negative binary entropy. -/

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The scalar trace coefficient for a positive-part threshold in the Cauchy window. -/

noncomputable section

open MeasureTheory Set

namespace D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy

/-- The hinge minus its endpoint chord, divided by the endpoint weight, is integrable
and integrates to negative binary entropy. -/
theorem hinge_chord_integral (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IntegrableOn (fun s => (max (s - t) 0 - s * (1 - t)) / (s * (1 - s)))
        (Ioo 0 1) volume ∧
      (∫ s in Ioo (0 : ℝ) 1, (max (s - t) 0 - s * (1 - t)) / (s * (1 - s))) =
        -Real.binEntropy t := by
  let f (s : ℝ) := (max (s - t) 0 - s * (1 - t)) / (s * (1 - s))
  change IntegrableOn f (Ioo 0 1) volume ∧ (∫ s in Ioo (0 : ℝ) 1, f s) = _
  have hz (h : EqOn f 0 (Ioo 0 1)) :
      IntegrableOn f (Ioo 0 1) volume ∧ (∫ s in Ioo (0 : ℝ) 1, f s) = 0 := by
    have hz' : f =ᵐ[volume.restrict (Ioo 0 1)] (0 : ℝ → ℝ) :=
      (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall h)
    exact ⟨(integrable_zero _ _ _).congr hz'.symm, by rw [integral_congr_ae hz']; simp⟩
  rcases ht₀.eq_or_lt with h₀ | h₀
  · rw [← h₀, Real.binEntropy_zero, neg_zero]
    apply hz
    intro s hs
    simp [f, ← h₀, max_eq_left hs.1.le]
  rcases ht₁.eq_or_lt with h₁ | h₁
  · rw [h₁, Real.binEntropy_one, neg_zero]
    apply hz
    intro s hs
    simp [f, h₁, max_eq_right (sub_nonpos.mpr hs.2.le)]
  let left (s : ℝ) := -(1 - t) * (1 - s)⁻¹
  let right (s : ℝ) := -t * s⁻¹
  have hl : EqOn f left (Ioo 0 t) := by
    intro s hs
    dsimp [f, left]
    rw [max_eq_right (sub_nonpos.mpr hs.2.le)]
    field_simp [hs.1.ne', sub_ne_zero.mpr (hs.2.trans h₁).ne']
    ring
  have hr : EqOn f right (Ioo t 1) := by
    intro s hs
    dsimp [f, right]
    rw [max_eq_left (sub_nonneg.mpr hs.1.le)]
    field_simp [(h₀.trans hs.1).ne', sub_ne_zero.mpr hs.2.ne']
    ring
  have hcl : ContinuousOn left (Icc 0 t) := by
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ ?_)
    exact fun s hs => sub_ne_zero.mpr (hs.2.trans_lt h₁).ne'
  have hcr : ContinuousOn right (Icc t 1) := by
    refine continuousOn_const.mul (continuousOn_id.inv₀ ?_)
    exact fun s hs => (h₀.trans_le hs.1).ne'
  have hil : IntegrableOn f (Ioo 0 t) volume :=
    (hcl.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      hl.symm measurableSet_Ioo
  have hir : IntegrableOn f (Ioo t 1) volume :=
    (hcr.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      hr.symm measurableSet_Ioo
  have hil' : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀.le).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).2 hil)
  have hir' : IntervalIntegrable f volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h₁.le).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).2 hir)
  have hleft : (∫ s in (0 : ℝ)..t, left s) = (1 - t) * Real.log (1 - t) := by
    dsimp [left]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ => s⁻¹) 1, sub_zero,
      integral_inv_of_pos (sub_pos.mpr h₁) zero_lt_one, one_div, Real.log_inv]
    ring
  have hright : (∫ s in t..(1 : ℝ), right s) = t * Real.log t := by
    dsimp [right]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h₀ zero_lt_one,
      one_div, Real.log_inv]
    ring
  refine ⟨((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).1
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hil'.trans hir'))), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hil' hir']
  have hcongr {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (h : EqOn f g (Ioo a b)) :
      (∫ s in a..b, f s) = ∫ s in a..b, g s := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h
  rw [hcongr h₀.le hl, hcongr h₁.le hr, hleft, hright, Real.binEntropy, Real.log_inv, Real.log_inv]
  ring

end D5.S3.Analytic.Fourier.CauchyWindowHingeEntropy
