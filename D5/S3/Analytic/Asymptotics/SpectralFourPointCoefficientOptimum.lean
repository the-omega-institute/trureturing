/- GID: D5/S3/Analytic/Asymptotics/SpectralFourPointCoefficientOptimum
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralFourPointCoefficientOptimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two linear constraints determine the unique optimal four-point coefficients. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal coefficients for a four-point contrast

Two linear inequalities bound the coefficients of the first and second
forward differences. Their intersection maximizes the first coefficient
after normalization by the sum of the absolute sample coefficients.
-/

namespace SpectralFourPointCoefficientOptimum

/-- Both constraints are saturated at the unique maximizer of the normalized
first-difference coefficient. The same pair maximizes that coefficient
before normalization. -/
theorem spectral_four_point_coefficient_optimum (h C q : ℝ)
    (hh : 0 < h) (hC : 0 < C) (hq : 0 < q) :
    let K := q / (h + C)
    let E := h * K
    let score := fun k e : ℝ => e / (8 + 4 * k + 2 * e)
    0 < K ∧ 0 < E ∧ E = q - C * K ∧
    score K E = h * q / (8 * (h + C) + (4 + 2 * h) * q) ∧
    ∀ k e : ℝ, 0 ≤ k → 0 ≤ e → e ≤ h * k → e ≤ q - C * k →
      e ≤ E ∧ score k e ≤ score K E ∧
      (score k e = score K E ↔ k = K ∧ e = E) := by
  let K := q / (h + C)
  let E := h * K
  let score := fun k e : ℝ => e / (8 + 4 * k + 2 * e)
  have hp : 0 < h + C := add_pos hh hC
  have hK : 0 < K := div_pos hq hp
  have hE : 0 < E := mul_pos hh hK
  have hKq : K * (h + C) = q := div_mul_cancel₀ _ hp.ne'
  have hsat : E = q - C * K := by
    dsimp only [E]
    linarith
  have hden (k e : ℝ) (hk : 0 ≤ k) (he : 0 ≤ e) : 0 < 8 + 4*k + 2*e := by
    linarith
  have hdenStar := hden K E hK.le hE.le
  have hvalue : score K E = h * q / (8 * (h + C) + (4 + 2 * h) * q) := by
    have hbig : 0 < 8 * (h + C) + (4 + 2 * h) * q := by
      exact add_pos (mul_pos (by norm_num) hp) (mul_pos (by linarith) hq)
    apply (div_eq_div_iff hdenStar.ne' hbig.ne').2
    calc
      E * (8 * (h + C) + (4 + 2 * h) * q) =
          h * (K * (h + C)) * (8 + 4*K + 2*E) := by rw [← hKq]; dsimp only [E]; ring
      _ = _ := by rw [hKq]
  refine ⟨hK,hE,hsat,hvalue,?_⟩
  intro k e hk he hleft hright
  have hbudget : e ≤ E := by
    have hleft' := mul_le_mul_of_nonneg_left hleft hC.le
    have hright' := mul_le_mul_of_nonneg_left hright hh.le
    have hEeq : E * (h + C) = h*q := by
      dsimp only [E]
      rw [mul_assoc, hKq]
    apply (mul_le_mul_iff_of_pos_right hp).1
    linarith
  have hbudget0 := sub_nonneg.mpr hbudget
  have hleft0 := sub_nonneg.mpr hleft
  have hdeficit :
      E*(8 + 4*k + 2*e) - e*(8 + 4*K + 2*E) =
        8*(E-e) + 4*K*(h*k-e) := by dsimp only [E]; ring
  refine ⟨hbudget, ?_, ?_⟩
  · apply (div_le_div_iff₀ (hden k e hk he) hdenStar).2
    have hpos : 0 ≤ 8*(E-e) + 4*K*(h*k-e) :=
      add_nonneg (mul_nonneg (by norm_num) hbudget0)
        (mul_nonneg (mul_nonneg (by norm_num) hK.le) hleft0)
    linarith
  · constructor
    · intro hEq
      have hcross := (div_eq_div_iff (hden k e hk he).ne' hdenStar.ne').1 hEq
      have ha0 : 0 ≤ 8*(E-e) := mul_nonneg (by norm_num) hbudget0
      have hb0 : 0 ≤ 4*K*(h*k-e) := mul_nonneg (mul_nonneg (by norm_num) hK.le) hleft0
      have hε : e = E := by linarith
      have hmul : (4*K)*(h*k-e) = 0 := by linarith
      have hfourK : 0 < 4*K := mul_pos (by norm_num) hK
      have hzero : h*k - e = 0 := (mul_eq_zero.mp hmul).resolve_left hfourK.ne'
      have hk' : h*k = h*K := by
        change e = h * K at hε
        linarith
      exact ⟨(mul_left_cancel₀ hh.ne' hk'), hε⟩
    · intro ⟨hk', he'⟩
      rw [hk', he']

end SpectralFourPointCoefficientOptimum
