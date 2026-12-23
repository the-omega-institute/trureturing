/- GID: D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The balance and crossing equations give angle bounds and a threshold witness. -/

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment

noncomputable section

namespace ThresholdBounds

/-- The balance equation forces the source balancing angle below π/12. -/
private theorem balance_angle_lt_pi_div_twelve
    {a θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 6)
    (hbalance : 2 * Real.cos (Real.pi / 6 - θ) - 2 * (1 - a) * Real.cos θ =
      Real.sqrt 3 * a) :
    θ < Real.pi / 12 := by
  by_contra hθ
  have hθlo : Real.pi / 12 ≤ θ := le_of_not_gt hθ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos₁ : Real.cos (Real.pi / 12) ≤ Real.cos (Real.pi / 6 - θ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcos₂ : Real.cos θ ≤ Real.cos (Real.pi / 12) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hθlo
  have hstrict : Real.sqrt 3 / 2 < Real.cos (Real.pi / 12) := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hweighted : 0 ≤ (1 - a) * (Real.cos (Real.pi / 12) - Real.cos θ) :=
    mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hcos₂)
  have hgap : 0 < a * (Real.cos (Real.pi / 12) - Real.sqrt 3 / 2) :=
    mul_pos ha (sub_pos.mpr hstrict)
  nlinarith only [hbalance, hcos₁, hweighted, hgap]

/-- The crossing equation has the tangent formula used in the source. -/
private theorem crossing_tan_formula
    {θ φ : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi / 12)
    (hφ : 0 < φ) (hφ' : φ < Real.pi / 6)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ))) :
    Real.tan φ = Real.cos (Real.pi / 6 + θ) /
      (2 - Real.sin (Real.pi / 6 + θ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcφ : Real.cos φ ≠ 0 := by
    exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hden : 2 - Real.sin (Real.pi / 6 + θ) ≠ 0 := by
    have hs : Real.sin (Real.pi / 6 + θ) ≤ 1 := Real.sin_le_one _
    linarith
  rw [show Real.pi / 6 - (φ - θ) = Real.pi / 6 + θ - φ by ring,
    Real.cos_sub] at hcross
  rw [Real.tan_eq_sin_div_cos]
  apply (div_eq_div_iff hcφ hden).2
  nlinarith only [hcross]

/-- The tangent of the crossing angle exceeds one half. -/
private theorem crossing_tan_gt_half
    {θ φ : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi / 12)
    (hφ : 0 < φ) (hφ' : φ < Real.pi / 6)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ))) :
    (1 : ℝ) / 2 < Real.tan φ := by
  let u : ℝ := Real.pi / 6 + θ
  let v : ℝ := Real.sin u
  have hu₀ : 0 < u := by
    dsimp [u]
    linarith [Real.pi_pos]
  have hu₁ : u < Real.pi / 4 := by
    dsimp [u]
    linarith only [hθ']
  have hsin₀ : Real.sin 0 < Real.sin u :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu₀
  have hv₀ : 0 < v := by simpa [v] using hsin₀
  have hsin₁ : Real.sin u < Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu₁
  have hsqrt : Real.sqrt (2 : ℝ) < 8 / 5 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 8 / 5)).1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hv₁ : v < (4 : ℝ) / 5 := by
    rw [Real.sin_pi_div_four] at hsin₁
    change Real.sin u < (4 : ℝ) / 5
    linarith only [hsin₁, hsqrt]
  have hcos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hden : 0 < 2 - v := by linarith only [hv₁]
  have hunit : v ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hdiff : 4 * Real.cos u ^ 2 - (2 - v) ^ 2 = v * (4 - 5 * v) := by
    linear_combination 4 * hunit
  have hdiff_pos : 0 < 4 * Real.cos u ^ 2 - (2 - v) ^ 2 := by
    rw [hdiff]
    exact mul_pos hv₀ (by linarith only [hv₁])
  have hsq : ((2 - v) / 2) ^ 2 < Real.cos u ^ 2 := by
    nlinarith only [hdiff_pos]
  have hhalf : (2 - v) / 2 < Real.cos u :=
    (sq_lt_sq₀ (div_nonneg hden.le (by norm_num)) hcos.le).1 hsq
  rw [crossing_tan_formula hθ hθ' hφ hφ' hcross]
  change (1 : ℝ) / 2 < Real.cos u / (2 - v)
  exact (lt_div_iff₀ hden).2 (by linarith only [hhalf])

/-- The balance and crossing equations give the angle bounds and the tangent bound. -/
theorem angle_facts_of_balance_crossing
    {a θ φ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 6)
    (hφ : 0 < φ) (hφ' : φ < Real.pi / 2)
    (hbalance : 2 * Real.cos (Real.pi / 6 - θ) - 2 * (1 - a) * Real.cos θ =
      Real.sqrt 3 * a)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ))) :
    0 < θ ∧ θ < Real.pi / 12 ∧ θ < φ ∧ φ < Real.pi / 6 ∧ (1 : ℝ) / 2 < Real.tan φ := by
  have hθsmall := balance_angle_lt_pi_div_twelve ha ha1 hθ hθ' hbalance
  have hφle : φ ≤ Real.pi / 6 := by
    by_contra! hφgt
    have hsin : Real.sin (Real.pi / 6) < Real.sin φ :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hφ'.le⟩ hφgt
    rw [Real.sin_pi_div_six] at hsin
    linarith only [hsin, hcross, Real.cos_le_one (Real.pi / 6 - (φ - θ))]
  have hφsmall : φ < Real.pi / 6 := by
    rcases lt_or_eq_of_le hφle with hlt | rfl
    · exact hlt
    have hcos : Real.cos θ < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos]) hθ
    rw [Real.cos_zero] at hcos
    rw [show Real.pi / 6 - (Real.pi / 6 - θ) = θ by ring, Real.sin_pi_div_six] at hcross
    linarith only [hcos, hcross]
  have htan := crossing_tan_gt_half hθ hθsmall hφ hφsmall hcross
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'⟩
  have hcos_sq : (1 : ℝ) / 2 < Real.cos φ ^ 2 := by
    have hcos_double : 0 < Real.cos (2 * φ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [two_mul, Real.cos_add] at hcos_double
    nlinarith only [hcos_double, Real.sin_sq_add_cos_sq φ]
  have hsin : (1 : ℝ) / 2 * Real.cos φ < Real.sin φ :=
    (lt_div_iff₀ hcos).1 (by simpa only [Real.tan_eq_sin_div_cos] using htan)
  have hsin_double : (1 : ℝ) / 2 < Real.sin (2 * φ) := by
    rw [two_mul, Real.sin_add]
    nlinarith only [mul_lt_mul_of_pos_right hsin hcos, hcos_sq]
  have hφlarge : Real.pi / 12 < φ := by
    by_contra! hφle'
    have hsin_le : Real.sin (2 * φ) ≤ Real.sin (Real.pi / 6) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    rw [Real.sin_pi_div_six] at hsin_le
    exact (not_lt_of_ge hsin_le) hsin_double
  exact ⟨hθ, hθsmall, hθsmall.trans hφlarge, hφsmall, htan⟩

end ThresholdBounds

namespace ThresholdExistence

open Set
open Real

/-- Equation (37), with b = (1-a)/2. -/
private def Balance (a θ : ℝ) : Prop :=
  2 * cos (π / 6 - θ) - 2 * (1 - a) * cos θ = sqrt 3 * a

/-- The crossing of (41) and (42) for positive a. -/
private def Crossing (θ φ : ℝ) : Prop :=
  2 * sin φ = cos (π / 6 - (φ - θ))

/-- The common balancing value (38). -/
def areaStar (θ : ℝ) : ℝ := cos (π / 6 - θ) / 4

/-- Equation (41), with b = (1-a)/2. -/
private def B (a φ : ℝ) : ℝ := a / 2 * sin φ + (1 - a) / 4 * cos φ

/-- An admissible parameter and angle pair satisfying (37), the crossing, and (44). -/
def IsThresholdTriple (a θ φ : ℝ) : Prop :=
  a ∈ Ico (1 / 3 : ℝ) 1 ∧ θ ∈ Ioo 0 (π / 6) ∧ φ ∈ Ioo θ (π / 6) ∧
    Balance a θ ∧ Crossing θ φ ∧ B a φ = areaStar θ

/-- Equation (42), with b = (1-a)/2. -/
private def G (a θ φ : ℝ) : ℝ :=
  a / 4 * cos (π / 6 + θ - φ) + (1 - a) / 4 * cos φ

private theorem sqrt_three_lt_two : sqrt (3 : ℝ) < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]

private theorem cos_gt_sqrt_three_half {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < π / 6) :
    sqrt 3 / 2 < cos θ := by
  rw [← cos_pi_div_six]
  exact cos_lt_cos_of_nonneg_of_le_pi hθ (by linarith [pi_pos]) hθ'

private def residual (a θ : ℝ) : ℝ :=
  2 * cos (π / 6 - θ) - 2 * (1 - a) * cos θ - sqrt 3 * a

private theorem residual_eq_zero {a θ : ℝ} : residual a θ = 0 ↔ Balance a θ := by
  simp [residual, Balance, sub_eq_zero]

private theorem residual_strictMonoOn {a : ℝ} (ha : a < 1) :
    StrictMonoOn (residual a) (Icc 0 (π / 6)) := by
  intro x hx y hy hxy
  have hcos₁ : cos (π / 6 - x) < cos (π / 6 - y) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith [hx.1, pi_pos])
      (by linarith)
  have hcos₂ : cos y < cos x :=
    cos_lt_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2, pi_pos]) hxy
  have hw := mul_lt_mul_of_pos_left hcos₂ (sub_pos.mpr ha)
  dsimp [residual]
  nlinarith only [hcos₁, hw]

private theorem balance_exists {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ θ ∈ Ioo 0 (π / 12), Balance a θ := by
  have hleft : residual a 0 < 0 := by
    unfold residual
    rw [sub_zero, cos_pi_div_six, cos_zero]
    have hp := mul_pos (sub_pos.mpr sqrt_three_lt_two) (sub_pos.mpr ha')
    nlinarith only [hp]
  have hright : 0 < residual a (π / 12) := by
    unfold residual
    rw [show π / 6 - π / 12 = π / 12 by ring]
    have hc := cos_gt_sqrt_three_half (θ := π / 12) (by linarith [pi_pos])
      (by linarith [pi_pos])
    have hp := mul_pos ha (sub_pos.mpr hc)
    nlinarith only [hp]
  have hcont : Continuous (residual a) := by unfold residual; fun_prop
  obtain ⟨θ, hθ, hz⟩ :=
    intermediate_value_Ioo (by linarith [pi_pos] : 0 ≤ π / 12)
      hcont.continuousOn (show 0 ∈ Ioo (residual a 0) (residual a (π / 12)) from ⟨hleft, hright⟩)
  exact ⟨θ, hθ, residual_eq_zero.mp hz⟩

/-- The coefficient of cos θ in the expanded balance. -/
private def k (a : ℝ) : ℝ := sqrt 3 - 2 * (1 - a)

/-- Equation (40), the positive-root formula for cos θ. -/
private def balanceCos (a : ℝ) : ℝ :=
  (sqrt 3 * a * k a + sqrt (1 + k a ^ 2 - 3 * a ^ 2)) / (1 + k a ^ 2)

/-- The continuous balancing-angle parameter. -/
private def balanceAngle (a : ℝ) : ℝ := arccos (balanceCos a)

private theorem balance_expanded {a θ : ℝ} (hb : Balance a θ) :
    sin θ + k a * cos θ = sqrt 3 * a := by
  unfold Balance at hb
  rw [cos_sub, cos_pi_div_six, sin_pi_div_six] at hb
  unfold k
  linarith

private theorem balanceCos_eq {a θ : ℝ} (ha : a < 1)
    (hθ : θ ∈ Ioo 0 (π / 6)) (hb : Balance a θ) : balanceCos a = cos θ := by
  have hlin := balance_expanded hb
  have hsin : 0 < sin (π / 6 - θ) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1, pi_pos])
  have hsin' : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hp : 0 < cos θ - k a * sin θ := by
    have he : cos θ - k a * sin θ =
        2 * sin (π / 6 - θ) + 2 * (1 - a) * sin θ := by
      rw [sin_sub, sin_pi_div_six, cos_pi_div_six]
      unfold k
      ring
    rw [he]
    positivity
  have hsq : (cos θ - k a * sin θ) ^ 2 = 1 + k a ^ 2 - 3 * a ^ 2 := by
    calc
      _ = (1 + k a ^ 2) * (sin θ ^ 2 + cos θ ^ 2) -
          (sin θ + k a * cos θ) ^ 2 := by ring
      _ = _ := by
        rw [sin_sq_add_cos_sq, hlin, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
  have hs : sqrt (1 + k a ^ 2 - 3 * a ^ 2) = cos θ - k a * sin θ := by
    rw [← hsq, sqrt_sq_eq_abs, abs_of_pos hp]
  unfold balanceCos
  rw [hs, ← hlin]
  apply (div_eq_iff (show 1 + k a ^ 2 ≠ 0 by positivity)).2
  ring

private theorem balanceAngle_eq {a θ : ℝ} (ha : a < 1)
    (hθ : θ ∈ Ioo 0 (π / 6)) (hb : Balance a θ) : balanceAngle a = θ := by
  unfold balanceAngle
  rw [balanceCos_eq ha hθ hb, arccos_cos hθ.1.le (by linarith [hθ.2, pi_pos])]

private theorem balanceAngle_spec {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    balanceAngle a ∈ Ioo 0 (π / 12) ∧ Balance a (balanceAngle a) := by
  obtain ⟨θ, hθ, hb⟩ := balance_exists ha ha'
  have hθ' : θ ∈ Ioo 0 (π / 6) := ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  rw [balanceAngle_eq ha' hθ' hb]
  exact ⟨hθ, hb⟩

private theorem continuous_balanceAngle : Continuous balanceAngle := by
  apply continuous_arccos.comp
  unfold balanceCos
  apply Continuous.div
  · unfold k; fun_prop
  · unfold k; fun_prop
  · intro a
    positivity

/-- The crossing angle in (43), as a function of the balancing angle. -/
private def crossingAngle (θ : ℝ) : ℝ :=
  arctan (cos (π / 6 + θ) / (2 - sin (π / 6 + θ)))

private theorem continuous_crossingAngle : Continuous crossingAngle := by
  apply continuous_arctan.comp
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro θ
    linarith [sin_le_one (π / 6 + θ)]

/-- The arctangent parameter satisfies the crossing equation. -/
private theorem crossingAngle_equation (θ : ℝ) : Crossing θ (crossingAngle θ) := by
  have hd : 0 < 2 - sin (π / 6 + θ) := by linarith [sin_le_one (π / 6 + θ)]
  have hc : 0 < cos (crossingAngle θ) := cos_arctan_pos _
  have ht : tan (crossingAngle θ) = cos (π / 6 + θ) / (2 - sin (π / 6 + θ)) :=
    tan_arctan _
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hd.ne'] at ht
  unfold Crossing
  rw [show π / 6 - (crossingAngle θ - θ) = π / 6 + θ - crossingAngle θ by ring, cos_sub]
  linarith

private theorem crossingAngle_eq {θ φ : ℝ} (hθ : θ ∈ Ioo 0 (π / 12))
    (hφ : φ ∈ Ioo θ (π / 6)) (hcross : Crossing θ φ) : crossingAngle θ = φ := by
  have hφ₀ := hθ.1.trans hφ.1
  have htan := ThresholdBounds.crossing_tan_formula hθ.1 hθ.2 hφ₀ hφ.2 hcross
  unfold crossingAngle
  rw [← htan]
  exact arctan_tan (by linarith [pi_pos]) (by linarith [hφ.2, pi_pos])

private theorem crossingAngle_spec {a θ : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hθ : θ ∈ Ioo 0 (π / 6)) (hb : Balance a θ) :
    θ < crossingAngle θ ∧ crossingAngle θ < π / 6 ∧
      1 / 2 < tan (crossingAngle θ) ∧ Crossing θ (crossingAngle θ) := by
  have hpos : 0 < crossingAngle θ := by
    apply arctan_pos.mpr
    exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩)
      (by linarith [sin_le_one (π / 6 + θ)])
  have hcross := crossingAngle_equation θ
  obtain ⟨_, _, hlt, hlt', htan⟩ := ThresholdBounds.angle_facts_of_balance_crossing
    ha ha' hθ.1 hθ.2 hpos (arctan_lt_pi_div_two _) hb hcross
  exact ⟨hlt, hlt', htan, hcross⟩

/-- Equality of the two angular bounds is the crossing equation. -/
private theorem crossing_iff_B_eq_G {a θ φ : ℝ} (ha : 0 < a) :
    Crossing θ φ ↔ B a φ = G a θ φ := by
  unfold Crossing B G
  rw [show π / 6 - (φ - θ) = π / 6 + θ - φ by ring]
  constructor
  · intro h
    linear_combination a / 4 * h
  · intro h
    have h' : a / 4 * (2 * sin φ - cos (π / 6 + θ - φ)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with hzero | hz
    · linarith
    · linarith


private theorem areaStar_eq {a θ : ℝ} (hb : Balance a θ) :
    areaStar θ = sqrt 3 * a / 8 + (1 - a) / 4 * cos θ := by
  unfold areaStar Balance at *
  linarith

/-- The line-width lower bound is strictly increasing on [0, π/6]. -/
private theorem B_strictMonoOn {a : ℝ} (ha : a ∈ Ico (1 / 3 : ℝ) 1) :
    StrictMonoOn (B a) (Icc 0 (π / 6)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold B
    fun_prop
  · intro φ hφ
    have hφ' : φ ∈ Icc 0 (π / 6) := interior_subset hφ
    have hd : HasDerivAt (B a) (a / 2 * cos φ - (1 - a) / 4 * sin φ) φ := by
      unfold B
      convert ((hasDerivAt_sin φ).const_mul (a / 2)).add
        ((hasDerivAt_cos φ).const_mul ((1 - a) / 4)) using 1 <;> ring
    rw [hd.deriv]
    have hcos : 1 / 2 < cos φ := by
      have hc := cos_le_cos_of_nonneg_of_le_pi hφ'.1
        (by linarith [pi_pos] : π / 6 ≤ π) hφ'.2
      rw [cos_pi_div_six] at hc
      have hs : 1 < sqrt (3 : ℝ) := by
        nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg (3 : ℝ)]
      linarith
    have hsin : sin φ ≤ 1 / 2 := by
      rw [← sin_pi_div_six]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ'.1, pi_pos])
        (by linarith [pi_pos]) hφ'.2
    have h₁ := mul_lt_mul_of_pos_left hcos (show 0 < a / 2 by linarith [ha.1])
    have h₂ := mul_le_mul_of_nonneg_left hsin (show 0 ≤ (1 - a) / 4 by linarith [ha.2])
    linarith only [h₁, h₂, ha.1]

/-- Proposition 2.4's exact cosine comparison at the lower endpoint. -/
private theorem lower_endpoint_cos {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 6))
    (hb : Balance (15 / 32) θ) : 63 / 64 < cos θ := by
  let x := arccos (63 / 64)
  have hcx : cos x = 63 / 64 := cos_arccos (by norm_num) (by norm_num)
  have hx : 0 < x := arccos_pos.mpr (by norm_num)
  have hs3 : sqrt (3 : ℝ) < 26 / 15 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg (3 : ℝ)]
  have hx' : x < π / 6 := by
    have hclt : cos (π / 6) < 63 / 64 := by
      rw [cos_pi_div_six]
      linarith
    have h := arccos_lt_arccos (x := cos (π / 6)) (y := 63 / 64)
      (neg_one_le_cos _) hclt (by norm_num)
    rwa [arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])] at h
  have hsx : 11 / 64 < sin x := by
    have hspos := sin_pos_of_pos_of_lt_pi hx (by linarith [hx', pi_pos])
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 11 / 64) hspos.le).1
    have hu := sin_sq_add_cos_sq x
    rw [hcx] at hu
    nlinarith only [hu]
  have hs3' : 17 / 10 < sqrt (3 : ℝ) := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg (3 : ℝ)]
  have hr : 0 < residual (15 / 32) x := by
    unfold residual
    rw [cos_sub, cos_pi_div_six, sin_pi_div_six, hcx]
    linarith only [hsx, hs3']
  have hlt : θ < x := by
    by_contra! hge
    have hm := (residual_strictMonoOn (a := 15 / 32) (by norm_num)).monotoneOn
      (show x ∈ Icc 0 (π / 6) from ⟨hx.le, hx'.le⟩)
      (Ioo_subset_Icc_self hθ) hge
    rw [residual_eq_zero.mpr hb] at hm
    linarith
  rw [← hcx]
  exact cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (by linarith [hx', pi_pos]) hlt

/-- The strict negative sign at a = 15/32 in Proposition 2.4. -/
private theorem lower_endpoint {θ φ : ℝ} (hθ : θ ∈ Ioo 0 (π / 6))
    (hφ : φ ∈ Ioo θ (π / 6)) (hb : Balance (15 / 32) θ) :
    B (15 / 32) φ < areaStar θ := by
  have hlt := B_strictMonoOn (a := 15 / 32) (by norm_num : (15 / 32 : ℝ) ∈ Ico (1 / 3) 1)
    (show φ ∈ Icc 0 (π / 6) from ⟨(hθ.1.trans hφ.1).le, hφ.2.le⟩)
    (show π / 6 ∈ Icc 0 (π / 6) from ⟨by linarith [pi_pos], le_rfl⟩) hφ.2
  have hc := lower_endpoint_cos hθ hb
  have hs3 : sqrt (3 : ℝ) < 26 / 15 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg (3 : ℝ)]
  have hupper : B (15 / 32) (π / 6) < areaStar θ := by
    rw [areaStar_eq hb]
    unfold B
    rw [sin_pi_div_six, cos_pi_div_six]
    linarith only [hc, hs3]
  exact hlt.trans hupper

private theorem strictConcaveOn_cos_Icc : StrictConcaveOn ℝ (Icc (-(π / 2)) (π / 2)) cos := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) continuousOn_cos fun x hx => ?_
  rw [interior_Icc] at hx
  simp [cos_pos_of_mem_Ioo hx]

/-- Strict concavity of the two cosine factors gives the positive sign at a = 1/2. -/
private theorem upper_endpoint {θ φ : ℝ} (hθ : θ ∈ Ioo 0 (π / 6))
    (hφ : φ ∈ Ioo θ (π / 6)) (hb : Balance (1 / 2) θ) (hc : Crossing θ φ) :
    areaStar θ < B (1 / 2) φ := by
  let u := (π / 6 - φ) / (π / 6 - θ)
  let v := (φ - θ) / (π / 6 - θ)
  have hd : 0 < π / 6 - θ := sub_pos.mpr hθ.2
  have hu : 0 < u := div_pos (sub_pos.mpr hφ.2) hd
  have hv : 0 < v := div_pos (sub_pos.mpr hφ.1) hd
  have huv : u + v = 1 := by
    dsimp [u, v]
    rw [← add_div]
    apply (div_eq_iff hd.ne').2
    ring
  have hcomb : u * θ + v * (π / 6) = φ := by
    dsimp [u, v]
    simp only [div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hd.ne').2
    ring
  have hcomb' : v * θ + u * (π / 6) = π / 6 + θ - φ := by
    dsimp [u, v]
    simp only [div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hd.ne').2
    ring
  have hθmem : θ ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  have hπmem : π / 6 ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h₁ := strictConcaveOn_cos_Icc.2 hθmem hπmem hθ.2.ne hu hv huv
  have h₂ := strictConcaveOn_cos_Icc.2 hθmem hπmem hθ.2.ne hv hu
    (show v + u = 1 by linarith)
  simp only [smul_eq_mul] at h₁ h₂
  rw [hcomb] at h₁
  rw [hcomb'] at h₂
  have hsum : u * cos θ + v * cos (π / 6) + (v * cos θ + u * cos (π / 6)) =
      cos θ + cos (π / 6) := by
    calc
      _ = (u + v) * (cos θ + cos (π / 6)) := by ring
      _ = _ := by rw [huv, one_mul]
  have hlt : cos θ + cos (π / 6) < cos φ + cos (π / 6 + θ - φ) := by
    simpa only [hsum] using add_lt_add h₁ h₂
  rw [cos_pi_div_six] at hlt
  rw [(crossing_iff_B_eq_G (a := 1 / 2) (by norm_num)).mp hc, areaStar_eq hb]
  unfold G
  linarith only [hlt]

/-- The scalar function whose zero is the analytic threshold. -/
private def difference (a : ℝ) : ℝ :=
  B a (crossingAngle (balanceAngle a)) - areaStar (balanceAngle a)

private theorem continuous_difference : Continuous difference := by
  unfold difference B areaStar
  have hθ := continuous_balanceAngle
  have hφ := continuous_crossingAngle.comp hθ
  fun_prop

/-- The analytic threshold has a witness strictly between the two exact endpoints. -/
theorem threshold_exists :
    ∃ a ∈ Ioo (15 / 32 : ℝ) (1 / 2), ∃ θ φ : ℝ, IsThresholdTriple a θ φ := by
  have hleft : difference (15 / 32) < 0 := by
    obtain ⟨hθ, hb⟩ := balanceAngle_spec (a := 15 / 32) (by norm_num) (by norm_num)
    have hθ' : balanceAngle (15 / 32) ∈ Ioo 0 (π / 6) :=
      ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
    obtain ⟨hφ, hφ', _, _⟩ := crossingAngle_spec (by norm_num) (by norm_num) hθ' hb
    exact sub_neg.mpr (lower_endpoint hθ' ⟨hφ, hφ'⟩ hb)
  have hright : 0 < difference (1 / 2) := by
    obtain ⟨hθ, hb⟩ := balanceAngle_spec (a := 1 / 2) (by norm_num) (by norm_num)
    have hθ' : balanceAngle (1 / 2) ∈ Ioo 0 (π / 6) :=
      ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
    obtain ⟨hφ, hφ', _, hc⟩ := crossingAngle_spec (by norm_num) (by norm_num) hθ' hb
    exact sub_pos.mpr (upper_endpoint hθ' ⟨hφ, hφ'⟩ hb hc)
  obtain ⟨a, ha, haz⟩ := intermediate_value_Ioo
    (by norm_num : (15 / 32 : ℝ) ≤ 1 / 2) continuous_difference.continuousOn
    (show 0 ∈ Ioo (difference (15 / 32)) (difference (1 / 2)) from ⟨hleft, hright⟩)
  have ha₀ : 0 < a := by linarith [ha.1]
  have ha₁ : a < 1 := by linarith [ha.2]
  obtain ⟨hθ, hb⟩ := balanceAngle_spec ha₀ ha₁
  have hθ' : balanceAngle a ∈ Ioo 0 (π / 6) := ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  obtain ⟨hφ, hφ', _, hc⟩ := crossingAngle_spec ha₀ ha₁ hθ' hb
  exact ⟨a, ha, balanceAngle a, crossingAngle (balanceAngle a),
    ⟨by linarith [ha.1], ha₁⟩, hθ', ⟨hφ, hφ'⟩, hb, hc, sub_eq_zero.mp haz⟩

private theorem balanceAngle_strictAntiOn :
    StrictAntiOn balanceAngle (Ico (1 / 3 : ℝ) 1) := by
  intro a ha b hb hab
  obtain ⟨hθa, hbal_a⟩ := balanceAngle_spec (a := a) (by linarith [ha.1]) ha.2
  obtain ⟨hθb, hbal_b⟩ := balanceAngle_spec (a := b) (by linarith [hb.1]) hb.2
  apply lt_of_not_ge
  intro horder
  have hshift : cos (π / 6 - balanceAngle a) ≤ cos (π / 6 - balanceAngle b) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [hθb.2, pi_pos])
      (by linarith [hθa.1, pi_pos]) (by linarith only [horder])
  have hcos : cos (balanceAngle b) ≤ cos (balanceAngle a) :=
    cos_le_cos_of_nonneg_of_le_pi hθa.1.le (by linarith [hθb.2, pi_pos]) horder
  have hangle := mul_le_mul_of_nonneg_left hcos (sub_nonneg.mpr hb.2.le)
  have hcos_a : sqrt 3 / 2 < cos (balanceAngle a) := by
    rw [← cos_pi_div_six]
    exact cos_lt_cos_of_nonneg_of_le_pi hθa.1.le (by linarith [pi_pos])
      (by linarith [hθa.2, pi_pos])
  -- At the old balance angle the residual increases strictly with the parameter.
  have hparam := mul_pos (sub_pos.mpr hab)
    (show 0 < 2 * cos (balanceAngle a) - sqrt 3 by linarith only [hcos_a])
  unfold Balance at hbal_a hbal_b
  nlinarith only [hshift, hangle, hparam, hbal_a, hbal_b]

private theorem crossingAngle_strictAntiOn :
    StrictAntiOn crossingAngle (Ioo 0 (π / 12)) := by
  have hden (u : ℝ) : 0 < 2 - sin u := by linarith [sin_le_one u]
  have hratio :
      StrictAntiOn (fun u : ℝ => cos u / (2 - sin u)) (Ioo (π / 6) (π / 4)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact (continuous_cos.div (continuous_const.sub continuous_sin)
        (fun u => (hden u).ne')).continuousOn
    · intro u hu
      have hu' : u ∈ Ioo (π / 6) (π / 4) := interior_subset hu
      have hsin : (1 : ℝ) / 2 < sin u := by
        rw [← sin_pi_div_six]
        exact strictMonoOn_sin
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
          ⟨by linarith [hu'.1, pi_pos], by linarith [hu'.2, pi_pos]⟩ hu'.1
      have hd := (hasDerivAt_cos u).fun_div ((hasDerivAt_sin u).const_sub 2) (hden u).ne'
      rw [hd.deriv]
      refine div_neg_of_neg_of_pos ?_ (pow_pos (hden u) 2)
      change (-sin u) * (2 - sin u) - cos u * (-cos u) < 0
      nlinarith only [sin_sq_add_cos_sq u, hsin]
  have hshift {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 12)) :
      π / 6 + θ ∈ Ioo (π / 6) (π / 4) :=
    ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  intro θ hθ ψ hψ hθψ
  unfold crossingAngle
  exact arctan_lt_arctan_iff.mpr (hratio (hshift hθ) (hshift hψ)
    (by linarith only [hθψ]))

private theorem B_lt_of_parameter_lt {a b φ : ℝ} (hab : a < b)
    (hφ : φ ∈ Icc 0 (π / 6)) (htan : 1 / 2 < tan φ) : B a φ < B b φ := by
  have hcos : 0 < cos φ :=
    cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2, pi_pos]⟩
  rw [tan_eq_sin_div_cos] at htan
  have hsin := (lt_div_iff₀ hcos).mp htan
  have hprod := mul_pos (sub_pos.mpr hab)
    (show 0 < 2 * sin φ - cos φ by linarith only [hsin])
  unfold B
  nlinarith only [hprod]

/-- The scalar threshold difference is strictly increasing on the admissible interval. -/
private theorem difference_strictMonoOn : StrictMonoOn difference (Ico (1 / 3 : ℝ) 1) := by
  intro a ha b hb hab
  have ha₀ : 0 < a := by linarith [ha.1]
  have hb₀ : 0 < b := by linarith [hb.1]
  obtain ⟨hθa, hbala⟩ := balanceAngle_spec ha₀ ha.2
  obtain ⟨hθb, hbalb⟩ := balanceAngle_spec hb₀ hb.2
  have hθlt := balanceAngle_strictAntiOn ha hb hab
  have hφlt := crossingAngle_strictAntiOn hθb hθa hθlt
  obtain ⟨hφa₀, hφa₁, htan, _⟩ := crossingAngle_spec ha₀ ha.2
    ⟨hθa.1, by linarith [hθa.2, pi_pos]⟩ hbala
  obtain ⟨hφb₀, hφb₁, _, _⟩ := crossingAngle_spec hb₀ hb.2
    ⟨hθb.1, by linarith [hθb.2, pi_pos]⟩ hbalb
  have hφa : crossingAngle (balanceAngle a) ∈ Icc 0 (π / 6) :=
    ⟨(hθa.1.trans hφa₀).le, hφa₁.le⟩
  have hφb : crossingAngle (balanceAngle b) ∈ Icc 0 (π / 6) :=
    ⟨(hθb.1.trans hφb₀).le, hφb₁.le⟩
  have hB := (B_lt_of_parameter_lt hab hφa htan).trans
    (B_strictMonoOn hb hφa hφb hφlt)
  have harea : areaStar (balanceAngle b) < areaStar (balanceAngle a) := by
    unfold areaStar
    refine div_lt_div_of_pos_right ?_ (by norm_num)
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθa.2, pi_pos])
      (by linarith [hθb.1, pi_pos]) (by linarith only [hθlt])
  unfold difference
  linarith only [hB, harea]

private theorem difference_eq_zero_of_threshold {a θ φ : ℝ}
    (h : IsThresholdTriple a θ φ) : difference a = 0 := by
  obtain ⟨ha, hθ, hφ, hbal, hcross, harea⟩ := h
  have ha₀ : 0 < a := by linarith [ha.1]
  have hθsmall : θ ∈ Ioo 0 (π / 12) :=
    ⟨hθ.1, ThresholdBounds.balance_angle_lt_pi_div_twelve ha₀ ha.2 hθ.1 hθ.2 hbal⟩
  unfold difference
  rw [balanceAngle_eq ha.2 hθ hbal, crossingAngle_eq hθsmall hφ hcross]
  exact sub_eq_zero.mpr harea

/-- Two admissible threshold triples have the same parameter. -/
private theorem threshold_parameter_unique {a b θ φ ψ χ : ℝ}
    (h : IsThresholdTriple a θ φ) (h' : IsThresholdTriple b ψ χ) : a = b :=
  difference_strictMonoOn.injOn h.1 h'.1
    ((difference_eq_zero_of_threshold h).trans (difference_eq_zero_of_threshold h').symm)

/-- Every admissible threshold parameter lies in the strict endpoint interval. -/
theorem threshold_parameter_bounds {a θ φ : ℝ} (h : IsThresholdTriple a θ φ) :
    a ∈ Ioo (15 / 32 : ℝ) (1 / 2) := by
  obtain ⟨b, hb, θb, φb, h'⟩ := threshold_exists
  rwa [threshold_parameter_unique h h']

end ThresholdExistence

end

end D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment
