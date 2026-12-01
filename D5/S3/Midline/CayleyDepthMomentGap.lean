/- GID: D5/S3/Midline/CayleyDepthMomentGap
   digest: The first two centered fidelity moments distinguish one and two
     applications of a conjugate-paired phase on the small Cayley arc. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Midline.CayleyDepthMomentGap

open MeasureTheory

/-- The cosine of a doubled phase, written in its original cosine coordinate. -/
noncomputable def twiceCos (c : ℝ) : ℝ := 2 * c ^ 2 - 1

/-- Both successive doubling gaps are positive throughout the open short arc. -/
theorem doubling_gaps_pos {c : ℝ} (hlo : 1 / 2 < c) (hhi : c < 1) :
    0 < c - twiceCos c ∧ 0 < twiceCos c - twiceCos (twiceCos c) := by
  have factor (x : ℝ) : x - twiceCos x = (1 - x) * (2 * x + 1) := by
    unfold twiceCos
    ring
  have hleft : 0 < 1 - twiceCos c := by
    unfold twiceCos
    nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + c by linarith)]
  have hright : 0 < 2 * twiceCos c + 1 := by
    unfold twiceCos
    nlinarith [mul_pos (show 0 < 2 * c - 1 by linarith) (show 0 < 2 * c + 1 by linarith)]
  constructor
  · rw [factor c]
    exact mul_pos (sub_pos.mpr hhi) (by linarith)
  · rw [factor (twiceCos c)]
    exact mul_pos hleft hright

/-- The short phase interval gives strictly ordered first, second and fourth harmonics. -/
theorem cosine_depth_gaps_pos {θ : ℝ} (hpos : 0 < θ) (hshort : θ < Real.pi / 3) :
    0 < Real.cos θ - Real.cos (2 * θ) ∧
      0 < Real.cos (2 * θ) - Real.cos (4 * θ) := by
  have hlo := Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hshort
  rw [Real.cos_pi_div_three] at hlo
  have hhi := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
    (show θ ≤ Real.pi by linarith [Real.pi_pos]) hpos
  rw [Real.cos_zero] at hhi
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ), Real.cos_two_mul θ]
  exact doubling_gaps_pos hlo hhi

/-- Averaging two conjugate phases cancels the sine component at any reference. -/
theorem conjugate_pair_observation (θ α : ℝ) :
    (Real.cos (θ - α) + Real.cos (-θ - α)) / 2 = Real.cos θ * Real.cos α := by
  rw [Real.cos_sub, Real.cos_sub, Real.cos_neg, Real.sin_neg]
  ring

/-- In any integrable preparation on positive short angles, the two mean gaps are positive. -/
theorem mean_depth_gaps_pos {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    [IsProbabilityMeasure μ] (θ : ι → ℝ) (hpos : ∀ x, 0 < θ x)
    (hshort : ∀ x, θ x < Real.pi / 3)
    (h₁ : Integrable (fun x => Real.cos (θ x)) μ)
    (h₂ : Integrable (fun x => Real.cos (2 * θ x)) μ)
    (h₄ : Integrable (fun x => Real.cos (4 * θ x)) μ) :
    0 < (∫ x, Real.cos (θ x) ∂μ) - (∫ x, Real.cos (2 * θ x) ∂μ) ∧
    0 < (∫ x, Real.cos (2 * θ x) ∂μ) - (∫ x, Real.cos (4 * θ x) ∂μ) := by
  have positive_gap {f g : ι → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
      (hfg : ∀ x, 0 < f x - g x) : 0 < (∫ x, f x ∂μ) - (∫ x, g x ∂μ) := by
    rw [← integral_sub hf hg]
    apply (integral_pos_iff_support_of_nonneg (fun x => (hfg x).le) (hf.sub hg)).2
    have hs : Function.support (fun x => f x - g x) = Set.univ := by
      ext x
      simp [Function.mem_support, (hfg x).ne']
    change 0 < μ (Function.support (fun x => f x - g x))
    simp [hs]
  exact ⟨positive_gap h₁ h₂ (fun x => (cosine_depth_gaps_pos (hpos x) (hshort x)).1),
    positive_gap h₂ h₄ (fun x => (cosine_depth_gaps_pos (hpos x) (hshort x)).2)⟩

/-- For phase reference α (twice the spinor reference angle), the two absolute
    depth contrasts have a uniform positive lower bound when both gaps are positive. -/
theorem reference_gap_bound (A B α : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    min A B / 2 ≤ max |A * Real.cos α| |B * Real.cos (2 * α)| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
  by_cases hc : (1 : ℝ) / 2 ≤ |Real.cos α|
  · calc
      min A B / 2 ≤ A / 2 := by linarith [min_le_left A B]
      _ = A * (1 / 2) := by ring
      _ ≤ A * |Real.cos α| := mul_le_mul_of_nonneg_left hc hA
      _ ≤ _ := le_max_left _ _
  · have hs := (sq_le_sq₀ (abs_nonneg (Real.cos α)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)).2
        (le_of_lt (lt_of_not_ge hc))
    rw [sq_abs] at hs
    have hd : Real.cos (2 * α) ≤ -(1 / 2) := by
      rw [Real.cos_two_mul]
      nlinarith
    have hdabs : (1 : ℝ) / 2 ≤ |Real.cos (2 * α)| := by
      rw [abs_of_nonpos (show Real.cos (2 * α) ≤ 0 by linarith)]
      linarith
    calc
      min A B / 2 ≤ B / 2 := by linarith [min_le_right A B]
      _ = B * (1 / 2) := by ring
      _ ≤ B * |Real.cos (2 * α)| := mul_le_mul_of_nonneg_left hdabs hB
      _ ≤ _ := le_max_right _ _

theorem at_least_one_reference_gap_ne_zero (A B α : ℝ) (hA : 0 < A) (hB : 0 < B) :
    A * Real.cos α ≠ 0 ∨ B * Real.cos (2 * α) ≠ 0 := by
  by_cases h : A * Real.cos α = 0
  · right
    intro h'
    have hbound := reference_gap_bound A B α hA.le hB.le
    rw [h, h', abs_zero, max_self] at hbound
    linarith [lt_min hA hB]
  · exact Or.inl h

#print axioms mean_depth_gaps_pos
#print axioms reference_gap_bound

end D5.S3.Midline.CayleyDepthMomentGap
