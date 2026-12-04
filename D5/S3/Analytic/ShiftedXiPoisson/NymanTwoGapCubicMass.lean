/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanTwoGapCubicMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Evaluate the cubic mass of two ordered nonnegative gaps. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass

open NymanCubicGapDefect (cubicGapMass)
open NymanMultipleGapCompensation (nodeFactor)
open NymanQuantitativeGapError (gapDefect cauchyTail cauchyTail_integrable cauchyTail_mass)

private theorem two_gap_residual_eq {p q u : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hu : 0 < u) :
    (∑ i : Fin 2, ((![p, q] : Fin 2 → ℝ) i) ^ 2) -
      gapDefect (![p, q] : Fin 2 → ℝ) u * u ^ 2 =
      (q ^ 4 * cauchyTail q u - p ^ 4 * cauchyTail p u) / (q ^ 2 - p ^ 2) := by
  have hq : 0 < q := hp.trans_lt hpq
  have hpden : 0 < u ^ 2 + p ^ 2 := by positivity
  have hqden : 0 < u ^ 2 + q ^ 2 := by positivity
  have hden : 0 < q ^ 2 - p ^ 2 := by
    rw [show q ^ 2 - p ^ 2 = (q - p) * (q + p) by ring]
    exact mul_pos (sub_pos.mpr hpq) (add_pos_of_pos_of_nonneg hq hp)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, gapDefect, nodeFactor, cauchyTail,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hpden.ne', hqden.ne', hden.ne']
  <;> ring

/-- For distinct ordered nonnegative gaps, the cubic mass is a divided difference. -/
theorem cubicGapMass_pair {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    cubicGapMass (![p, q] : Fin 2 → ℝ) = 2 * (q ^ 5 - p ^ 5) / (q ^ 2 - p ^ 2) := by
  unfold cubicGapMass
  change (4 / Real.pi) * (∫ u in Ioi (0 : ℝ),
      (∑ i : Fin 2, ((![p, q] : Fin 2 → ℝ) i) ^ 2) -
        gapDefect (![p, q] : Fin 2 → ℝ) u * u ^ 2) = _
  have hpint : IntegrableOn (fun u => p ^ 4 * cauchyTail p u) (Ioi 0) :=
    ((cauchyTail_integrable p).const_mul (p ^ 4)).integrableOn
  have hqint : IntegrableOn (fun u => q ^ 4 * cauchyTail q u) (Ioi 0) :=
    ((cauchyTail_integrable q).const_mul (q ^ 4)).integrableOn
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => two_gap_residual_eq hp hpq hu),
    integral_div, integral_sub hqint hpint, integral_const_mul, integral_const_mul,
    cauchyTail_mass, cauchyTail_mass, abs_of_nonneg hp, abs_of_nonneg (hp.trans hpq.le)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  <;> ring

/-- The two-gap cubic term dominates twice the cube of the larger gap. -/
theorem two_le_cubicGapMass_pair {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    2 * q ^ 3 ≤ cubicGapMass (![p, q] : Fin 2 → ℝ) := by
  rw [cubicGapMass_pair hp hpq]
  have hq : 0 < q := hp.trans_lt hpq
  have hden : 0 < q ^ 2 - p ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hpq hp (by decide))
  apply (le_div_iff₀ hden).mpr
  have h : 0 ≤ (q ^ 3 - p ^ 3) * p ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp hpq.le 3)) (sq_nonneg p)
  nlinarith only [h]

end D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass
