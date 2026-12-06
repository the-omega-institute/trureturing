/- GID: D5/S3/Weil/CayleyLaguerre/CosineJensenAllDegree
   generality: G
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/CosineJensenAllDegree
   mirror-E: none(waiver:analytic-family-counterexample)
   anchors: []
   utility: none
   digest: The shift-zero cosine Jensen tower in every nominal degree at least two is hyperbolic exactly at the closed exponential bound. -/

import D5.S3.Weil.CayleyLaguerre.CosineJensenSecant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree

open Polynomial
open D5.S3.Zeros.Jensen.JensenPolynomialObstruction
open D5.S3.Weil.CayleyLaguerre.CosineJensenHeatObstruction
open D5.S3.Weil.CayleyLaguerre.CosineJensenSecant

private theorem cosine_power_lower_bound (m : ℕ) (hm : 3 ≤ m) :
    1 - Real.pi ^ 2 / (2 * (m : ℝ)) ≤ Real.cos (Real.pi / m) ^ m := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by positivity
  have hquot : (Real.pi / (m : ℝ)) ^ 2 ≤ 2 := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hmpos)).mpr
    have hpi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    have hmsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hmR 2
    nlinarith
  have hbase : 0 ≤ 1 - (Real.pi / (m : ℝ)) ^ 2 / 2 := by linarith
  have hpow : (1 - (Real.pi / (m : ℝ)) ^ 2 / 2) ^ m ≤
      Real.cos (Real.pi / m) ^ m :=
    pow_le_pow_left₀ hbase Real.one_sub_sq_div_two_le_cos m
  have hbern : 1 + (m : ℝ) * ((1 - (Real.pi / (m : ℝ)) ^ 2 / 2) - 1) ≤
      (1 - (Real.pi / (m : ℝ)) ^ 2 / 2) ^ m := by
    exact one_add_mul_sub_le_pow (by linarith) m
  calc
    1 - Real.pi ^ 2 / (2 * (m : ℝ)) =
        1 + (m : ℝ) * ((1 - (Real.pi / (m : ℝ)) ^ 2 / 2) - 1) := by
          field_simp [ne_of_gt hmpos]
          ring
    _ ≤ (1 - (Real.pi / (m : ℝ)) ^ 2 / 2) ^ m := hbern
    _ ≤ Real.cos (Real.pi / m) ^ m := hpow

/-- Every shift-zero cosine Jensen row of nominal degree at least two is hyperbolic exactly when
the constant mode lies in the closed amplitude interval. -/
theorem all_shift_zero_cosine_jensen_iff (c t : ℝ) :
    (∀ m : ℕ, 0 < m →
      PolynomialHyperbolic (jensenPolynomial (cosineHeatJet c t) (m + 1) 0)) ↔
      |c| ≤ Real.exp t := by
  constructor
  · intro h
    have hrow := h 1 (by norm_num)
    have hbounds :=
      (cosine_jensen_secant_iff c t 1 (by norm_num)).mp hrow
    have hupper : c ≤ Real.exp t := by
      by_contra hn
      have hgap : 0 < c - Real.exp t := sub_pos.mpr (lt_of_not_ge hn)
      have hcpos : 0 < c := (Real.exp_pos t).trans (lt_of_not_ge hn)
      obtain ⟨m, hm⟩ := exists_nat_gt
        (max 3 (c * Real.pi ^ 2 / (2 * (c - Real.exp t))))
      have hm3 : 3 ≤ m := by
        have hh : (3 : ℝ) < m := (le_max_left _ _).trans_lt hm
        exact_mod_cast hh.le
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hthreshold : c * Real.pi ^ 2 / (2 * (c - Real.exp t)) < m :=
        (le_max_right _ _).trans_lt hm
      have hproduct := (div_lt_iff₀ (by positivity : 0 < 2 * (c - Real.exp t))).mp
        hthreshold
      have hsmall : c * (Real.pi ^ 2 / (2 * (m : ℝ))) < c - Real.exp t := by
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
        nlinarith
      have hlower := mul_le_mul_of_nonneg_left (cosine_power_lower_bound m hm3) hcpos.le
      have hcut := ((cosine_jensen_secant_iff c t m (by omega)).mp (h m (by omega))).2
      nlinarith
    exact (abs_le).2 ⟨hbounds.1, hupper⟩
  · intro hc m hm
    apply (cosine_jensen_secant_iff c t m hm).mpr
    refine ⟨(abs_le.mp hc).1, ?_⟩
    let x : ℝ := Real.cos (Real.pi / m) ^ m
    have hxabs : |x| ≤ 1 := by
      dsimp [x]
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    have hcx : c * x ≤ |c| := by
      calc
        c * x ≤ |c * x| := le_abs_self _
        _ = |c| * |x| := abs_mul _ _
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hxabs (abs_nonneg _)
        _ = |c| := mul_one _
    exact hcx.trans hc

#print axioms all_shift_zero_cosine_jensen_iff

end D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree
