/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Data.Real.Sqrt]
   utility: none
   digest: The anchor-only design fails to attain a minimum on shallow triangles. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

/-! An anchor-only objective can decrease toward the excluded collision edge. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance

open Set
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter (weightedCost)
open AnchoredSamplingWeightedTransition
  (physicalDepth transformedCost weightedCost_eq_transformed)

attribute [local irreducible] weightedCost

private theorem anchorCost_strict_decrease {α a c b : ℝ} (hα : 0 < α)
    (ha : 0 < a) (hac : a < c) (hcb : c < b) (hb : b ≤ 2 / 3) :
    transformedCost α 0 0 (c, b) < transformedCost α 0 0 (a, b) := by
  let edge (u : ℝ) := 2 - u - b
  let firstDen (u : ℝ) := 2 * u ^ 2 * b * edge u
  let secondDen (u : ℝ) := 2 * u * b ^ 2 * edge u
  let firstNum := (1 - b) ^ 2 + 3
  let secondNum (u : ℝ) :=
    (1 - u) ^ 2 + (1 - u) * (1 - b) + (1 - b) ^ 2 - (1 - u) - (1 - b) + 3
  have hc : 0 < c := ha.trans hac
  have hbpos : 0 < b := hc.trans hcb
  have hea : 0 < edge a := by dsimp [edge]; linarith
  have hec : 0 < edge c := by dsimp [edge]; linarith
  have hlinear : a * edge a < c * edge c := by
    have h := mul_pos (sub_pos.mpr hac) (show 0 < 2 - a - c - b by linarith)
    dsimp [edge]
    nlinarith only [h]
  have hquadratic : a ^ 2 * edge a < c ^ 2 * edge c := calc
    a ^ 2 * edge a = a * (a * edge a) := by ring
    _ ≤ c * (a * edge a) :=
      mul_le_mul_of_nonneg_right hac.le (mul_nonneg ha.le hea.le)
    _ < c * (c * edge c) := mul_lt_mul_of_pos_left hlinear hc
    _ = c ^ 2 * edge c := by ring
  have hfirst : firstDen a < firstDen c := by
    simpa only [firstDen, mul_assoc, mul_left_comm] using
      mul_lt_mul_of_pos_left hquadratic (show 0 < 2 * b by positivity)
  have hsecond : secondDen a < secondDen c := by
    simpa only [secondDen, mul_assoc, mul_left_comm] using
      mul_lt_mul_of_pos_left hlinear (show 0 < 2 * b ^ 2 by positivity)
  have hF : 0 < firstNum := by dsimp [firstNum]; positivity
  have hH : 0 < secondNum a := by
    dsimp [secondNum]
    nlinarith only [sq_nonneg (1 - a), sq_nonneg (1 - b),
      mul_nonneg (show 0 ≤ 1 - a by linarith) (show 0 ≤ 1 - b by linarith), ha, hbpos]
  have hHle : secondNum c ≤ secondNum a := by
    have h := mul_nonneg (sub_nonneg.mpr hac.le) (show 0 ≤ 2 - a - c - b by linarith)
    dsimp [secondNum]
    nlinarith only [h]
  have hFa : 0 < firstDen a := by dsimp [firstDen]; positivity
  have hFc : 0 < firstDen c := hFa.trans hfirst
  have hHa : 0 < secondDen a := by dsimp [secondDen]; positivity
  have hHc : 0 < secondDen c := hHa.trans hsecond
  have hfirstCost : firstNum / firstDen c < firstNum / firstDen a :=
    (div_lt_div_iff₀ hFc hFa).mpr (mul_lt_mul_of_pos_left hfirst hF)
  have hsecondCost : secondNum c / secondDen c < secondNum a / secondDen a :=
    (div_le_div_of_nonneg_right hHle hHc.le).trans_lt
      ((div_lt_div_iff₀ hHc hHa).mpr (mul_lt_mul_of_pos_left hsecond hH))
  simpa only [transformedCost, Prod.fst, Prod.snd, zero_mul, add_zero,
    firstNum, secondNum, firstDen, secondDen, edge] using
      mul_lt_mul_of_pos_left (add_lt_add hfirstCost hsecondCost) hα

/-- At shallow scales, a design with only anchor uncertainty can always be improved. -/
theorem weighted_anchor_only_no_minimum {α t : ℝ} (hα : 0 < α)
    (ht : t ∈ Ioc (0 : ℝ) (8 / 9)) :
    ¬ ∃ z ∈ legalRatios, IsMinOn (fun z => weightedCost α 0 0 t z.1 z.2) legalRatios z := by
  rintro ⟨z, hz, hm⟩
  have htone : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  let a := 1 - Real.sqrt (1 - t * z.1)
  let b := 1 - Real.sqrt (1 - t * z.2)
  have hty : t * z.2 ≤ 8 / 9 := (mul_le_of_le_one_right ht.1.le hz.2.2).trans ht.2
  have hxy : t * z.1 < t * z.2 := mul_lt_mul_of_pos_left hz.2.1 ht.1
  have hrootx : 0 ≤ 1 - t * z.1 := by linarith
  have hrooty : 0 ≤ 1 - t * z.2 := by linarith
  have ha : 0 < a := by
    have hr := Real.sqrt_lt_sqrt hrootx (show 1 - t * z.1 < 1 by linarith [mul_pos ht.1 hz.1])
    exact sub_pos.mpr (by simpa using hr)
  have hab : a < b := sub_lt_sub_left
    (Real.sqrt_lt_sqrt hrooty (show 1 - t * z.2 < 1 - t * z.1 by linarith)) 1
  have hb : b ≤ 2 / 3 := by
    have hroot : (1 / 3 : ℝ) ≤ Real.sqrt (1 - t * z.2) :=
      (Real.le_sqrt (by norm_num) hrooty).mpr (by linarith)
    dsimp [b]
    linarith
  have hb₁ : b ≤ 1 := hb.trans (by norm_num)
  have hpa : physicalDepth a = t * z.1 := by
    dsimp [physicalDepth, a]
    nlinarith only [Real.sq_sqrt hrootx]
  have hpb : physicalDepth b = t * z.2 := by
    dsimp [physicalDepth, b]
    nlinarith only [Real.sq_sqrt hrooty]
  have hbt : physicalDepth b ≤ t := by
    rw [hpb]
    exact mul_le_of_le_one_right ht.1.le hz.2.2
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc := ha.trans hac
  have hpc : 0 < physicalDepth c := by
    unfold physicalDepth
    exact mul_pos hc (by linarith)
  have hpcb : physicalDepth c < physicalDepth b := by
    unfold physicalDepth
    nlinarith only [mul_pos (sub_pos.mpr hcb) (show 0 < 2 - c - b by linarith)]
  have hbx : physicalDepth b / t = z.2 := by rw [hpb, mul_comm, mul_div_cancel_right₀ _ ht.1.ne']
  have hax : physicalDepth a / t = z.1 := by rw [hpa, mul_comm, mul_div_cancel_right₀ _ ht.1.ne']
  have hlegal : (physicalDepth c / t, physicalDepth b / t) ∈ legalRatios :=
    ⟨div_pos hpc ht.1, div_lt_div_of_pos_right hpcb ht.1, hbx.symm ▸ hz.2.2⟩
  have hold : weightedCost α 0 0 t z.1 z.2 = t ^ 3 * transformedCost α 0 0 (a, b) := by
    simpa only [hax, hbx] using
      (weightedCost_eq_transformed hα.le (le_refl 0) (le_refl 0) htone ha hab hb₁ hbt)
  have hnew : weightedCost α 0 0 t (physicalDepth c / t) (physicalDepth b / t) =
      t ^ 3 * transformedCost α 0 0 (c, b) :=
    weightedCost_eq_transformed hα.le (le_refl 0) (le_refl 0) htone hc hcb hb₁ hbt
  have hmin : weightedCost α 0 0 t z.1 z.2 ≤
      weightedCost α 0 0 t (physicalDepth c / t) (physicalDepth b / t) := hm hlegal
  rw [hold, hnew] at hmin
  exact (not_lt_of_ge hmin)
    (mul_lt_mul_of_pos_left (anchorCost_strict_decrease hα ha hac hcb hb) (pow_pos ht.1 3))

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
