/- GID: D5/S3/Analytic/Fourier/CauchyCornerThinSign
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerThinSign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sign of the thin Cauchy correction and two-sided relative trace-norm deficit. -/

import D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Relative trace-norm deficit of a thin Cauchy corner -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set
open D5.S3.Analytic.Fourier.CauchyCornerTail
open D5.S3.Analytic.Fourier.CauchyCornerThinCorrection (cauchy_corner_thin_correction)

namespace D5.S3.Analytic.Fourier.CauchyCornerThinSign

local notation "vol" => (volume : Measure ℝ)

/-- The magnitude of the negative first relative correction on the full angle range. -/
theorem cauchy_corner_thin_coefficient_bounds (θ : ℝ) (hθ : 0 < θ) (hθπ : θ ≤ Real.pi / 2) :
    (Real.sin θ ^ 2 - Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3)) / (4 * θ) ∈
      Icc (θ / 60) (θ / 4) := by
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith only [hθπ, Real.pi_pos])
  have hsinθ := (Real.sin_lt hθ).le
  have hsquare := pow_le_pow_left₀ hsin hsinθ 2
  have hgap : θ ^ 2 - Real.sin θ ^ 2 ≤ θ ^ 4 / 3 := by
    have hprod := mul_le_mul (show θ - Real.sin θ ≤ θ ^ 3 / 6 by
        linarith only [Real.sin_ge_sub_cube hθ.le])
      (show θ + Real.sin θ ≤ 2 * θ by linarith only [hsinθ])
      (add_nonneg hθ.le hsin) (by positivity)
    nlinarith only [hprod]
  have hsqrt : Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3) ≤ θ ^ 2 / 3 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hgap]⟩
  have hchord : 2 * θ ≤ Real.sin θ * Real.pi := by
    have h := Real.mul_le_sin hθ.le hθπ
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ Real.pi_pos).1 h
  have hπ : Real.pi ^ 2 ≤ 10 :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2).trans (by norm_num)
  have hsin_lower : 4 * θ ^ 2 ≤ 10 * Real.sin θ ^ 2 := by
    calc
      4 * θ ^ 2 = (2 * θ) ^ 2 := by ring
      _ ≤ (Real.sin θ * Real.pi) ^ 2 := pow_le_pow_left₀ (by positivity) hchord 2
      _ = Real.pi ^ 2 * Real.sin θ ^ 2 := by ring
      _ ≤ 10 * Real.sin θ ^ 2 := mul_le_mul_of_nonneg_right hπ (sq_nonneg _)
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 4 * θ)).2
    nlinarith only [hsqrt, hsin_lower]
  · apply (div_le_iff₀ (by positivity : 0 < 4 * θ)).2
    nlinarith only [hsquare, Real.sqrt_nonneg ((θ ^ 2 - Real.sin θ ^ 2) / 3)]

private theorem arctan_min_bounds {s : ℝ} (hs : 0 ≤ s) :
    min s 1 / 2 ≤ Real.arctan s ∧ Real.arctan s ≤ (8 / 5) * min s 1 := by
  have hmin : 0 ≤ min s 1 := le_min hs zero_le_one
  have hderiv : ∀ x ∈ interior (Icc 0 (min s 1)), (1 / 2 : ℝ) ≤ deriv Real.arctan x := by
    intro x hx
    obtain ⟨hx₀, hx₁⟩ := interior_subset hx
    have hx₂ := pow_le_pow_left₀ hx₀ (hx₁.trans (min_le_right s 1)) 2
    rw [Real.deriv_arctan, inv_eq_one_div]
    exact (le_div_iff₀ (by positivity)).2 (by linarith only [hx₂])
  have hhalf := (convex_Icc (0 : ℝ) (min s 1)).mul_sub_le_image_sub_of_le_deriv
    Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
    hderiv 0 ⟨le_rfl, hmin⟩ (min s 1) ⟨hmin, le_rfl⟩ hmin
  rw [sub_zero, Real.arctan_zero, sub_zero] at hhalf
  refine ⟨(by linarith only [hhalf] : min s 1 / 2 ≤ Real.arctan (min s 1)).trans
    (Real.arctan_strictMono.monotone (min_le_left s 1)), ?_⟩
  by_cases h : s ≤ 1
  · rw [min_eq_left h]
    linarith only [Real.arctan_le_self hs, hs]
  · rw [min_eq_right (le_of_not_ge h)]
    linarith only [Real.arctan_lt_pi_div_two s, Real.pi_lt_d2]

/-- When the quadratic remainder is smaller than the first correction, the actual
Cauchy corner has a two-sided relative full trace-norm deficit. -/
theorem cauchy_corner_thin_deficit (r : ℝ) (J : Set ℝ) (θ ℓ : ℝ)
    (hr : 0 < r) (hrℓ : r ≤ ℓ / 960)
    (hJ : (∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s ∧ ℓ = min s 1) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2 ∧ ℓ = 1)) :
    ∃ (hK : MemLp (tailKernel 1 r J) 2 (Measure.prod vol vol))
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      1 - traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT /
        Real.sqrt (r * θ) ∈ Icc (r * ℓ / 240) (r * ℓ / 2) := by
  have hℓ : 0 < ℓ := by linarith only [hr, hrℓ]
  obtain ⟨hℓ₁, hlower, hupper, hθπ, hcorner⟩ :
      ℓ ≤ 1 ∧ ℓ / 2 ≤ θ ∧ θ ≤ (8 / 5) * ℓ ∧ θ ≤ Real.pi / 2 ∧
        ((∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
          (J = Ioi 0 ∧ θ = Real.pi / 2)) := by
    rcases hJ with ⟨s, hrs, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨h₁, h₂⟩ := arctan_min_bounds (hr.le.trans hrs)
      exact ⟨min_le_right _ _, h₁, h₂, (Real.arctan_lt_pi_div_two s).le,
        Or.inl ⟨s, hrs, rfl, rfl⟩⟩
    · exact ⟨le_rfl, by linarith only [Real.pi_gt_three], by linarith only [Real.pi_lt_d2],
        le_rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hθ : 0 < θ := by linarith only [hℓ, hlower]
  have hr₁ : r ≤ 1 / 2 := by linarith only [hrℓ, hℓ₁]
  obtain ⟨hK, hT, herror⟩ := cauchy_corner_thin_correction r J θ hr hr₁ hcorner
  let B := (Real.sin θ ^ 2 - Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3)) / (4 * θ)
  have hB : B ∈ Icc (θ / 60) (θ / 4) := cauchy_corner_thin_coefficient_bounds θ hθ hθπ
  have hB₁ : ℓ / 120 ≤ B := by linarith only [hlower, hB.1]
  have hB₂ : B ≤ (2 / 5) * ℓ := by linarith only [hupper, hB.2]
  have hneg : (-Real.sin θ ^ 2 + Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3)) / (4 * θ) =
      -B := by rw [← neg_div]; congr 1; ring
  rw [hneg, abs_le] at herror
  have hquad : 4 * r ^ 2 ≤ r * ℓ / 240 := by
    nlinarith only [mul_le_mul_of_nonneg_left hrℓ hr.le]
  have hfirst₁ := mul_le_mul_of_nonneg_left hB₁ hr.le
  have hfirst₂ := mul_le_mul_of_nonneg_left hB₂ hr.le
  refine ⟨hK, hT, ?_, ?_⟩
  · linarith only [herror.2, hquad, hfirst₁]
  · nlinarith only [herror.1, hquad, hfirst₂, mul_nonneg hr.le hℓ.le]

end D5.S3.Analytic.Fourier.CauchyCornerThinSign
