/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.IntegralEqImproper]
   utility: none
   digest: Separate the linear and quadratic finite-gap compensation errors. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation

/-! Product defects give a weighted integral estimate uniform in the relative gaps. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError

open scoped BigOperators

private theorem prod_defect_le {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∀ i ∈ s, q i ≤ 1) :
    1 - (∏ i ∈ s, q i) ≤ ∑ i ∈ s, (1 - q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hqi := hq1 i (Finset.mem_insert_self _ _)
    have h0 := fun j hj => hq0 j (Finset.mem_insert_of_mem hj)
    have h1 := fun j hj => hq1 j (Finset.mem_insert_of_mem hj)
    have hs1 := Finset.prod_le_one₀ h0 h1
    have hi' := ih h0 h1
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = (1 - q i) + q i * (1 - ∏ j ∈ s, q j) := by ring
      _ ≤ (1 - q i) + (1 - ∏ j ∈ s, q j) :=
        add_le_add le_rfl (mul_le_of_le_one_left (sub_nonneg.mpr hs1) hqi)
      _ ≤ _ := add_le_add le_rfl hi'

private theorem power_defect_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (j : ℕ) :
    1 - x^j ≤ (j : ℝ) * (1 - x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : x * (1 - x^j) ≤ 1 - x^j :=
      mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ hx0 hx1)) hx1
    rw [pow_succ', Nat.cast_succ]
    linarith


open MeasureTheory Set

private def gapDefect {L : ℕ} (p : Fin L → ℝ) (u : ℝ) : ℝ :=
  1 - ∏ i, u^2 / (u^2 + (p i)^2)

private theorem gapDefect_nonneg {L : ℕ} (p : Fin L → ℝ) (u : ℝ) :
    0 ≤ gapDefect p u := by
  apply sub_nonneg.mpr
  apply Finset.prod_le_one₀
  · intro i _
    positivity
  · intro i _
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (p i)]) (by positivity)

private theorem gapDefect_le {L : ℕ} (p : Fin L → ℝ) {u : ℝ} (hu : 0 < u) :
    gapDefect p u ≤ ∑ i, (p i)^2 / (u^2 + (p i)^2) := by
  unfold gapDefect
  refine (prod_defect_le Finset.univ (fun i => u^2 / (u^2 + (p i)^2))
    (by intro i _; positivity) (fun i _ => ?_)).trans ?_
  · exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (p i)]) (by positivity)
  · apply Finset.sum_le_sum
    intro i _
    have hden : 0 < u^2 + (p i)^2 := by positivity
    rw [le_div_iff₀ hden, sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    ring_nf
    rfl

private theorem gapDefect_mul_sq_le {L : ℕ} (p : Fin L → ℝ) {u : ℝ} (hu : 0 < u) :
    gapDefect p u * u^2 ≤ ∑ i, (p i)^2 := by
  calc
    _ ≤ (∑ i, (p i)^2 / (u^2 + (p i)^2)) * u^2 :=
      mul_le_mul_of_nonneg_right (gapDefect_le p hu) (sq_nonneg u)
    _ = ∑ i, (p i)^2 * (u^2 / (u^2 + (p i)^2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (sq_nonneg _) (div_le_one_of_le₀
        (by nlinarith [sq_nonneg (p i)]) (by positivity))

private theorem weighted_defect_bound {L N : ℕ} (p : Fin L → ℝ) (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j) {u : ℝ} (hu : 0 < u) :
    gapDefect p u * (∑ j, c j * (1 - ((1 + u^2)⁻¹)^(j.val + 1))) ≤
      ((∑ j, c j * (j.val + 1 : ℕ)) * ∑ i, (p i)^2) * (1 + u^2)⁻¹ := by
  let v : ℝ := (1 + u^2)⁻¹
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
  have hv : 1 - v = u^2 * v := by
    dsimp [v]
    field_simp
    ring
  calc
    _ ≤ gapDefect p u * ∑ j, (c j * (j.val + 1 : ℕ)) * (1 - v) := by
      apply mul_le_mul_of_nonneg_left _ (gapDefect_nonneg p u)
      apply Finset.sum_le_sum
      intro j _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (power_defect_le v hv0 hv1 (j.val + 1)) (hc j)
    _ = (∑ j, c j * (j.val + 1 : ℕ)) * (gapDefect p u * u^2) * v := by
      rw [← Finset.sum_mul, hv]
      ring
    _ ≤ _ := by
      have hc₁ : 0 ≤ ∑ j, c j * (j.val + 1 : ℕ) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (gapDefect_mul_sq_le p hu) hc₁) hv0

private def cauchyTail (a u : ℝ) : ℝ := a^2 / (u^2 + a^2)

private theorem cauchyTail_eq_scale {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    cauchyTail a u = (1 + (|a|⁻¹ * u)^2)⁻¹ := by
  have hA : |a| ≠ 0 := abs_ne_zero.mpr ha
  have hden : u^2 + a^2 ≠ 0 := (show 0 < u^2 + a^2 by positivity).ne'
  have hprofile : 1 + (|a|⁻¹ * u)^2 ≠ 0 := (show 0 < 1 + (|a|⁻¹ * u)^2 by positivity).ne'
  rw [cauchyTail]
  field_simp
  rw [sq_abs]
  ring

private theorem cauchyTail_integrable (a : ℝ) : Integrable (cauchyTail a) := by
  by_cases ha : a = 0
  · subst a
    rw [show cauchyTail 0 = fun _ => 0 from funext (fun u => by simp [cauchyTail])]
    exact integrable_zero _ _ _
  · rw [funext (cauchyTail_eq_scale ha)]
    exact integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero (abs_ne_zero.mpr ha))

private theorem cauchyTail_mass (a : ℝ) :
    (∫ u : ℝ in Ioi 0, cauchyTail a u) = (Real.pi / 2) * |a| := by
  by_cases ha : a = 0
  · simp [cauchyTail, ha]
  · simp_rw [cauchyTail_eq_scale ha]
    rw [integral_comp_mul_left_Ioi (fun v : ℝ => (1 + v^2)⁻¹) 0 (inv_pos.mpr (abs_pos.mpr ha))]
    simp [integral_Ioi_inv_one_add_sq, Real.arctan_zero, mul_comm]

private theorem cauchyTail_le_gapDefect {L : ℕ} (p : Fin L → ℝ) (i : Fin L) {u : ℝ}
    (hu : 0 < u) : cauchyTail (p i) u ≤ gapDefect p u := by
  let q : Fin L → ℝ := fun j => u^2 / (u^2 + (p j)^2)
  have hq0 (j : Fin L) : 0 ≤ q j := by dsimp [q]; positivity
  have hq1 (j : Fin L) : q j ≤ 1 := by
    dsimp [q]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (p j)]) (by positivity)
  have hq : (∏ j, q j) ≤ q i := by
    simpa using Finset.prod_le_prod_of_subset_of_le_one₀
      (f := q) (Finset.subset_univ {i}) (fun j _ => hq0 j) (fun j _ _ => hq1 j)
  have hden : 0 < u^2 + (p i)^2 := by positivity
  have htail : cauchyTail (p i) u = 1 - q i := by
    dsimp [cauchyTail, q]
    apply (div_eq_iff hden.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    ring
  rw [htail]
  exact sub_le_sub_left hq 1

private theorem gapDefect_integrableOn {L : ℕ} (p : Fin L → ℝ) :
    IntegrableOn (gapDefect p) (Ioi 0) := by
  have hsum : IntegrableOn (fun u => ∑ i, cauchyTail (p i) u) (Ioi 0) :=
    (integrable_finsetSum Finset.univ (fun i _ => cauchyTail_integrable (p i))).integrableOn
  have hm : Measurable (gapDefect p) := by unfold gapDefect; fun_prop
  refine hsum.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (gapDefect_nonneg p u)]
  exact gapDefect_le p hu

/-- Normalized mass of the difference between the gap product and its collapsed value. -/
def gapDefectMass {L : ℕ} (p : Fin L → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ u : ℝ in Ioi 0, gapDefect p u

private theorem gapDefectMass_bounds {L : ℕ} (p : Fin L → ℝ) (i : Fin L) :
    |p i| ≤ gapDefectMass p ∧ gapDefectMass p ≤ ∑ j, |p j| := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have h2π : 0 ≤ 2 / Real.pi := by positivity
  have hD := gapDefect_integrableOn p
  constructor
  · have h := setIntegral_mono_on (cauchyTail_integrable (p i)).integrableOn hD
      measurableSet_Ioi (fun _ hu => cauchyTail_le_gapDefect p i hu)
    have hb := mul_le_mul_of_nonneg_left h h2π
    have hc : (2 / Real.pi) * ((Real.pi / 2) * |p i|) = |p i| := by
      field_simp
    rw [cauchyTail_mass, hc] at hb
    exact hb
  · have hsum : IntegrableOn (fun u => ∑ j, cauchyTail (p j) u) (Ioi 0) :=
      (integrable_finsetSum Finset.univ (fun j _ => cauchyTail_integrable (p j))).integrableOn
    have h := setIntegral_mono_on hD hsum measurableSet_Ioi (fun _ hu => gapDefect_le p hu)
    rw [integral_finsetSum Finset.univ (fun j _ =>
      (cauchyTail_integrable (p j)).integrableOn)] at h
    simp_rw [cauchyTail_mass, ← Finset.mul_sum] at h
    have hb := mul_le_mul_of_nonneg_left h h2π
    unfold gapDefectMass
    convert hb using 1
    field_simp


private theorem gapDefect_scaled {L : ℕ} (p : Fin L → ℝ) {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    gapDefect (fun i => t * p i) (|t| * u) = gapDefect p u := by
  unfold gapDefect
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [mul_pow, sq_abs]
  rw [← mul_add, mul_div_mul_left _ _ (pow_ne_zero _ ht)]

private theorem gapDefectMass_scale {L : ℕ} (p : Fin L → ℝ) (t : ℝ) :
    gapDefectMass (fun i => t * p i) = |t| * gapDefectMass p := by
  by_cases ht : t = 0
  · subst t
    have heq : (∫ u : ℝ in Ioi 0, gapDefect (fun _ : Fin L => 0) u) = 0 := by
      calc
        _ = ∫ u : ℝ in Ioi 0, (fun _ : ℝ => (0 : ℝ)) u := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          have h : u^2 ≠ 0 := pow_ne_zero _ (show 0 < u from hu).ne'
          simp [gapDefect, h]
        _ = 0 := integral_zero _ _
    simp [gapDefectMass, heq]
  · have hchange := integral_comp_mul_left_Ioi' (gapDefect (fun i => t * p i)) 0
      (abs_pos.mpr ht)
    simp_rw [gapDefect_scaled p ht, mul_zero, smul_eq_mul] at hchange
    unfold gapDefectMass
    rw [← hchange]
    ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError

