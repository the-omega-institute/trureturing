/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/QuotientMaximum
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact maximization of the least-weight hull-radius estimate. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The least-weight quotient -/

namespace SimpleGraph.LpHullGap

/-- The maximizing least-weight parameter for the radius estimate. -/
noncomputable def quotientMaximizer (A δ b : ℝ) : ℝ :=
  if 2 * δ ≤ b * (A - δ) then 1
  else b * A / (δ * (1 + b) + Real.sqrt (δ ^ 2 * (1 + b) ^ 2 - b ^ 2 * A * δ))

/-- The coefficient obtained by maximizing the least-weight estimate. -/
noncomputable def radiusQuotient (A δ b y : ℝ) : ℝ :=
  (A - δ * y ^ 2) / (2 * (1 + b - b * y))

/-- The closed-form parameter attains the maximum on the unit interval. The attained
coefficient is strictly below the coefficient obtained by discarding the weight defect. -/
theorem quotientMaximizer_spec {A δ b : ℝ} (hδ : 0 < δ) (hA : δ ≤ A) (hb : 0 < b) :
    let y := quotientMaximizer A δ b
    0 ≤ y ∧ y ≤ 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, radiusQuotient A δ b x ≤ radiusQuotient A δ b y) ∧
      radiusQuotient A δ b y < A / 2 := by
  dsimp only
  let y := quotientMaximizer A δ b
  change 0 ≤ y ∧ y ≤ 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, radiusQuotient A δ b x ≤ radiusQuotient A δ b y) ∧
    radiusQuotient A δ b y < A / 2
  have hA' : 0 < A := hδ.trans_le hA
  have hden {x : ℝ} (hx : x ≤ 1) : 0 < 2 * (1 + b - b * x) := by
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hx)]
  have strict {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : radiusQuotient A δ b x < A / 2 := by
    apply (div_lt_div_iff₀ (hden hx₁) (by norm_num : (0 : ℝ) < 2)).2
    by_cases hx : x = 0
    · subst x
      nlinarith only [mul_pos hA' hb]
    · nlinarith only [mul_pos hδ (sq_pos_of_ne_zero hx), mul_nonneg (mul_nonneg hA'.le hb.le)
        (sub_nonneg.mpr hx₁)]
  by_cases hcase : 2 * δ ≤ b * (A - δ)
  · have hy : y = 1 := ite_eq_left hcase
    rw [hy]
    refine ⟨zero_le_one, le_rfl, fun x hx => ?_, strict zero_le_one le_rfl⟩
    apply (div_le_div_iff₀ (hden hx.2) (hden le_rfl)).2
    have hf : 0 ≤ (1 - x) * (b * (A - δ) - δ * (1 + x)) :=
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr
        ((show δ * (1 + x) ≤ 2 * δ by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hx.2)]).trans hcase))
    linarith only [show (A - δ * 1 ^ 2) * (2 * (1 + b - b * x)) -
      (A - δ * x ^ 2) * (2 * (1 + b - b * 1)) =
      2 * ((1 - x) * (b * (A - δ) - δ * (1 + x))) by ring, hf]
  · let K := δ * (1 + b)
    let R := δ ^ 2 * (1 + b) ^ 2 - b ^ 2 * A * δ
    have hK : 0 < K := mul_pos hδ (by linarith)
    have hR : δ ^ 2 < R := by
      have he : R = δ ^ 2 + δ * b * (2 * δ - b * (A - δ)) := by dsimp [R]; ring
      linarith only [he, mul_pos (mul_pos hδ hb) (sub_pos.mpr (lt_of_not_ge hcase))]
    have hR' : 0 ≤ R := (sq_nonneg δ).trans hR.le
    have hs := Real.sq_sqrt hR'
    have hs₀ := Real.sqrt_nonneg R
    have hlow : δ < Real.sqrt R := by nlinarith only [hs, hs₀, hδ, hR]
    have hhigh : Real.sqrt R < K := by
      have he : R = K ^ 2 - b ^ 2 * A * δ := by dsimp [R, K]; ring
      nlinarith only [he, hs, hs₀, hK, mul_pos (mul_pos (sq_pos_of_pos hb) hA') hδ]
    have hfactor : (K - Real.sqrt R) * (K + Real.sqrt R) = b * δ * (b * A) := by
      dsimp [R, K] at hs ⊢
      linarith only [hs, show (δ * (1 + b) - Real.sqrt (δ ^ 2 * (1 + b) ^ 2 - b ^ 2 * A * δ)) *
        (δ * (1 + b) + Real.sqrt (δ ^ 2 * (1 + b) ^ 2 - b ^ 2 * A * δ)) =
        δ ^ 2 * (1 + b) ^ 2 -
          Real.sqrt (δ ^ 2 * (1 + b) ^ 2 - b ^ 2 * A * δ) ^ 2 by ring]
    have hy : y = (K - Real.sqrt R) / (b * δ) := by
      change (if 2 * δ ≤ b * (A - δ) then 1 else b * A / (K + Real.sqrt R)) = _
      rw [ite_eq_right hcase]
      apply (div_eq_div_iff (add_pos_of_pos_of_nonneg hK hs₀).ne' (mul_pos hb hδ).ne').2
      linarith only [hfactor]
    have hy₀ : 0 ≤ y := hy.symm ▸ (div_nonneg (sub_nonneg.mpr hhigh.le) (mul_nonneg hb.le hδ.le))
    have hy₁ : y ≤ 1 := by
      rw [hy]
      apply (div_le_iff₀ (mul_pos hb hδ)).2
      dsimp [K]
      linarith only [hlow, show δ * (1 + b) = δ + b * δ by ring]
    have ht : b * δ * y = K - Real.sqrt R := by
      rw [hy]
      field_simp [hb.ne', hδ.ne']
    have hstationary : b * (A - δ * y ^ 2) = 2 * δ * y * (1 + b - b * y) := by
      have he : (K - b * δ * y) ^ 2 = R := by
        rw [ht, sub_sub_cancel, hs]
      have hscaled : b * δ *
          (b * (A - δ * y ^ 2) - 2 * δ * y * (1 + b - b * y)) = 0 := by
        dsimp [K, R] at he
        linear_combination he
      exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left (mul_pos hb hδ).ne')
    refine ⟨hy₀, hy₁, fun x hx => ?_, strict hy₀ hy₁⟩
    apply (div_le_div_iff₀ (hden hx.2) (hden hy₁)).2
    have hn := mul_nonneg (mul_nonneg hδ.le (show 0 ≤ 1 + b - b * y by linarith [hden hy₁]))
      (sq_nonneg (x - y))
    have he : (A - δ * y ^ 2) * (2 * (1 + b - b * x)) -
        (A - δ * x ^ 2) * (2 * (1 + b - b * y)) =
        2 * (δ * (1 + b - b * y) * (x - y) ^ 2) := by
      linear_combination (2 * (y - x)) * hstationary
    linarith only [he, hn]

end SimpleGraph.LpHullGap
