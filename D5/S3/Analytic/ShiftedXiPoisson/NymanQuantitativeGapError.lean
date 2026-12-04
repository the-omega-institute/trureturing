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

open NymanMultipleGapCompensation (nodeFactor positiveTail compensatedIntegrand
  compensated_integrand)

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

def gapDefect {L : ℕ} (p : Fin L → ℝ) (u : ℝ) : ℝ :=
  1 - nodeFactor p u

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
  unfold gapDefect nodeFactor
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
  have hm : Measurable (gapDefect p) := by unfold gapDefect nodeFactor; fun_prop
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
  unfold gapDefect nodeFactor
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
          simp [gapDefect, nodeFactor, h]
        _ = 0 := integral_zero _ _
    simp [gapDefectMass, heq]
  · have hchange := integral_comp_mul_left_Ioi' (gapDefect (fun i => t * p i)) 0
      (abs_pos.mpr ht)
    simp_rw [gapDefect_scaled p ht, mul_zero, smul_eq_mul] at hchange
    unfold gapDefectMass
    rw [← hchange]
    ring


open NymanZeroDepthResolventCorrection (profile profile_pow_integrable)

private def momentProfile {N : ℕ} (c : Fin N → ℝ) (u : ℝ) : ℝ :=
  ∑ j, c j * profile u^(j.val + 1)

private theorem momentProfile_integrable {N : ℕ} (c : Fin N → ℝ) :
    Integrable (momentProfile c) := by
  unfold momentProfile
  exact integrable_finsetSum Finset.univ fun j _ =>
    (profile_pow_integrable j.val).const_mul (c j)

private theorem profile_bounds (u : ℝ) : profile u ∈ Icc 0 1 := by
  unfold profile
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])⟩

private theorem momentProfile_nonneg {N : ℕ} (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j) (u : ℝ) : 0 ≤ momentProfile c u :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (pow_nonneg (profile_bounds u).1 _)

private theorem momentProfile_defect {N : ℕ} (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j) (u : ℝ) : 0 ≤ (∑ j, c j) - momentProfile c u := by
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_of_le_one_right (hc j) (pow_le_one₀ (profile_bounds u).1 (profile_bounds u).2)

private theorem gapDefect_le_one {L : ℕ} (p : Fin L → ℝ) (u : ℝ) : gapDefect p u ≤ 1 := by
  unfold gapDefect nodeFactor
  apply sub_le_self
  exact Finset.prod_nonneg fun i _ => by positivity

private theorem weightedMoment_integrableOn {L N : ℕ} (p : Fin L → ℝ) (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    IntegrableOn (fun u => gapDefect p u * momentProfile c u) (Ioi 0) := by
  have hm : Measurable (gapDefect p) := by unfold gapDefect nodeFactor; fun_prop
  refine (momentProfile_integrable c).integrableOn.mono'
    (hm.aestronglyMeasurable.mul (momentProfile_integrable c).integrableOn.aestronglyMeasurable) ?_
  apply ae_of_all
  intro u
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (gapDefect_nonneg p u) (momentProfile_nonneg c hc u))]
  exact mul_le_of_le_one_left (momentProfile_nonneg c hc u) (gapDefect_le_one p u)

private def weightedMomentError {L N : ℕ} (p : Fin L → ℝ) (c : Fin N → ℝ) : ℝ :=
  (4 / Real.pi) * ∫ u : ℝ in Ioi 0, gapDefect p u * momentProfile c u

private theorem weightedMomentError_bounds {L N : ℕ} (p : Fin L → ℝ) (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    2 * (∑ j, c j) * gapDefectMass p - weightedMomentError p c ∈
      Icc 0 (2 * ((∑ j, c j * (j.val + 1 : ℕ)) * ∑ i, (p i)^2)) := by
  let w : ℝ := ∑ j, c j
  let d : ℝ := (∑ j, c j * (j.val + 1 : ℕ)) * ∑ i, (p i)^2
  have hD := (gapDefect_integrableOn p).const_mul w
  have hM := weightedMoment_integrableOn p c hc
  have hE := hD.sub hM
  have hident :
      2 * w * gapDefectMass p - weightedMomentError p c =
        (4 / Real.pi) *
          ∫ u : ℝ in Ioi 0, (w * gapDefect p u - gapDefect p u * momentProfile c u) := by
    unfold gapDefectMass weightedMomentError
    rw [integral_sub hD hM, integral_const_mul]
    ring
  change _ ∈ Icc 0 (2 * d)
  rw [hident]
  have h₁ (u : ℝ) : 0 ≤ w * gapDefect p u - gapDefect p u * momentProfile c u := by
    rw [mul_comm w, ← mul_sub]
    exact mul_nonneg (gapDefect_nonneg p u) (momentProfile_defect c hc u)
  have h₂ (u : ℝ) (hu : u ∈ Ioi 0) :
      w * gapDefect p u - gapDefect p u * momentProfile c u ≤ d * profile u := by
    rw [mul_comm w, ← mul_sub]
    unfold momentProfile
    rw [show w = ∑ j, c j * 1 by simp [w], ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact weighted_defect_bound p c hc hu
  constructor
  · exact mul_nonneg (by positivity) (integral_nonneg (fun u => h₁ u))
  · have hI := setIntegral_mono_on hE
      (integrable_inv_one_add_sq.const_mul d).integrableOn measurableSet_Ioi h₂
    have hscaled := mul_le_mul_of_nonneg_left hI (show 0 ≤ 4 / Real.pi by positivity)
    rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
      at hscaled
    convert hscaled using 1
    have hpi := Real.pi_ne_zero
    field_simp
    ring


private theorem cauchyTail_pair_integrable (a b : ℝ) :
    Integrable (fun u => cauchyTail a u * cauchyTail b u) := by
  refine (cauchyTail_integrable a).mono' (by unfold cauchyTail; fun_prop) ?_
  apply ae_of_all
  intro u
  unfold cauchyTail
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (div_le_one_of_le₀ (by nlinarith [sq_nonneg u]) (by positivity))

private theorem cauchyTail_pair_mass_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ u : ℝ in Ioi 0, cauchyTail a u * cauchyTail b u) =
      (Real.pi / 2) * (a*b/(a+b)) := by
  have hb := ha.trans hab
  have hsum := add_pos ha hb
  have heq (u : ℝ) :
      cauchyTail a u * cauchyTail b u = (a^2*b^2) * ((u^2+a^2)*(u^2+b^2))⁻¹ := by
    simp only [cauchyTail, div_eq_mul_inv, mul_inv]
    ring
  simp_rw [heq]
  rw [integral_const_mul, NymanThreeEndpointThresholdScale.shape_integral a b ha hab]
  field_simp [ha.ne', hb.ne', hsum.ne']

private theorem cauchyTail_pair_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ u : ℝ in Ioi 0, cauchyTail a u * cauchyTail b u) =
      (Real.pi / 2) * (a*b/(a+b)) := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h, cauchyTail]
  rcases hb.eq_or_lt with h | hb
  · simp [← h, cauchyTail]
  rcases lt_trichotomy a b with hab | hab | hab
  · exact cauchyTail_pair_mass_lt ha hab
  · subst b
    have h (u : ℝ) : cauchyTail a u * cauchyTail a u = profile (a⁻¹ * u)^2 := by
      simp [cauchyTail_eq_scale ha.ne', abs_of_pos ha, profile, pow_two, mul_assoc]
    simp_rw [h]
    rw [integral_comp_mul_left_Ioi (fun u => profile u^2) 0 (inv_pos.mpr ha)]
    simp only [mul_zero, inv_inv, smul_eq_mul]
    have hm := NymanZeroDepthResolventCorrection.profile_moment 1
    rw [show (1 : ℕ) + 1 = 2 from rfl] at hm
    rw [hm]
    norm_num [Nat.centralBinom, Nat.choose]
    field_simp [ha.ne']
    ring
  · simpa only [mul_comm, add_comm] using cauchyTail_pair_mass_lt hb hab

/-- The mass for two nonnegative gaps, including a repeated or zero gap. -/
theorem gap_defect_mass_two :
    let M := gapDefectMass (L := 2)
    ∀ (p : Fin 2 → ℝ), 0 ≤ p 0 → 0 ≤ p 1 → 0 < p 0 + p 1 →
      M p = ((p 0)^2 + p 0*p 1 + (p 1)^2) / (p 0 + p 1) := by
  dsimp only
  intro p ha hb hsum
  have heq (u : ℝ) (hu : u ∈ Ioi 0) :
      gapDefect p u =
        cauchyTail (p 0) u + cauchyTail (p 1) u - cauchyTail (p 0) u*cauchyTail (p 1) u := by
    have hu' : 0 < u := hu
    have h₀ : u^2 + (p 0)^2 ≠ 0 := (show 0 < u^2 + (p 0)^2 by positivity).ne'
    have h₁ : u^2 + (p 1)^2 ≠ 0 := (show 0 < u^2 + (p 1)^2 by positivity).ne'
    rw [gapDefect, nodeFactor, Fin.prod_univ_two]
    unfold cauchyTail
    field_simp [h₀, h₁]
    ring
  unfold gapDefectMass
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  have hi₀ := (cauchyTail_integrable (p 0)).integrableOn (s := Ioi 0)
  have hi₁ := (cauchyTail_integrable (p 1)).integrableOn (s := Ioi 0)
  have hiSum : IntegrableOn (fun u => cauchyTail (p 0) u + cauchyTail (p 1) u) (Ioi 0) :=
    hi₀.add hi₁
  rw [integral_sub hiSum (cauchyTail_pair_integrable _ _).integrableOn,
    integral_add hi₀ hi₁, cauchyTail_mass, cauchyTail_mass, cauchyTail_pair_mass ha hb,
    abs_of_nonneg ha, abs_of_nonneg hb]
  have hpi := Real.pi_ne_zero
  field_simp [hsum.ne']
  ring


private def binomialWeight (n r j : ℕ) : ℕ := (n + r - 1 - j).choose r

private theorem binomialWeight_succ (n r j : ℕ) :
    binomialWeight (n + 1) r (j + 1) = binomialWeight n r j := by
  unfold binomialWeight
  congr 1
  omega

private theorem binomialWeight_zero (n r : ℕ) :
    binomialWeight (n + 1) r 0 = (n + r).choose r := by
  unfold binomialWeight
  congr 1
  omega

private theorem sum_binomialWeight (n r : ℕ) :
    (∑ j ∈ Finset.range n, binomialWeight n r j) = (n + r).choose (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp_rw [binomialWeight_succ]
    rw [ih, binomialWeight_zero, show n + 1 + r = (n + r) + 1 by omega,
      Nat.choose_succ_succ']
    omega

private theorem sum_weighted_binomialWeight (n r : ℕ) :
    (∑ j ∈ Finset.range n, (j + 1) * binomialWeight n r j) =
      (n + r + 1).choose (r + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [binomialWeight_succ, zero_add, one_mul]
    have hshift :
        (∑ j ∈ Finset.range n, (j + 1 + 1) * binomialWeight n r j) =
          (∑ j ∈ Finset.range n, (j + 1) * binomialWeight n r j) +
          ∑ j ∈ Finset.range n, binomialWeight n r j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [add_mul, one_mul]
    rw [hshift, ih]
    have hadd :
        (∑ j ∈ Finset.range n, binomialWeight n r j) + binomialWeight (n + 1) r 0 =
          (n + 1 + r).choose (r + 1) := by
      rw [← sum_binomialWeight, Finset.sum_range_succ']
      simp_rw [binomialWeight_succ]
    rw [add_assoc, hadd, show n + 1 + r = n + r + 1 by omega]
    simpa only [Nat.add_comm ((n + r + 1).choose (r + 1))] using
      (Nat.choose_succ_succ' (n + r + 1) (r + 1)).symm


private def natWeights (k r : ℕ) (j : Fin (k + 3)) : ℝ := binomialWeight (k + 3) r j.val

private theorem natWeights_nonneg (k r : ℕ) (j : Fin (k + 3)) :
    0 ≤ natWeights k r j := Nat.cast_nonneg _

private theorem momentProfile_natWeights (k r : ℕ) (u : ℝ) :
    momentProfile (natWeights k r) u = positiveTail (k + 3) r (profile u) := by
  unfold momentProfile positiveTail natWeights binomialWeight
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (((k + 3 + r - 1 - j).choose r : ℕ) : ℝ) * profile u^(j + 1))]

/-- Difference between the limiting zero-depth coefficient and the finite-gap integral. -/
def finiteGapError (k r : ℕ) (p : Fin (r + 1) → ℝ) : ℝ :=
  (4 / Real.pi) *
    ((∫ u : ℝ in Ioi 0, positiveTail (k + 3) r (profile u)) -
      ∫ u : ℝ in Ioi 0, compensatedIntegrand k r p u)

private theorem finiteGapError_eq (k r : ℕ) (p : Fin (r + 1) → ℝ) :
    finiteGapError k r p = weightedMomentError p (natWeights k r) := by
  unfold finiteGapError weightedMomentError
  simp_rw [compensated_integrand, ← momentProfile_natWeights]
  let B := momentProfile (natWeights k r)
  have hB : IntegrableOn B (Ioi 0) := (momentProfile_integrable _).integrableOn
  have hD : IntegrableOn (fun u => gapDefect p u * B u) (Ioi 0) :=
    weightedMoment_integrableOn p _ (natWeights_nonneg k r)
  have hprod (u : ℝ) : nodeFactor p u * B u = B u - gapDefect p u * B u := by
    unfold gapDefect nodeFactor
    ring
  change (4 / Real.pi) * ((∫ u : ℝ in Ioi 0, B u) -
    ∫ u : ℝ in Ioi 0, nodeFactor p u * B u) = _
  simp_rw [hprod]
  rw [integral_sub hB hD]
  ring

/-- The leading homogeneous term has an error bounded uniformly by the sum of squared gaps. -/
theorem finite_gap_error_quadratic_bound (r : ℕ) :
    let M := gapDefectMass (L := r + 1)
    ∀ (k : ℕ) (p : Fin (r + 1) → ℝ),
      2 * ((k + 3 + r).choose (r + 1) : ℝ) * M p - finiteGapError k r p ∈
        Icc 0 (2 * ((k + 3 + r + 1).choose (r + 2) : ℝ) * ∑ i, (p i)^2) := by
  dsimp only
  intro k p
  have h := weightedMomentError_bounds p (natWeights k r) (natWeights_nonneg k r)
  have hs : (∑ j, natWeights k r j) = ((k + 3 + r).choose (r + 1) : ℝ) := by
    unfold natWeights
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (binomialWeight (k + 3) r j : ℝ))]
    exact_mod_cast sum_binomialWeight (k + 3) r
  have hw : (∑ j, natWeights k r j * (j.val + 1 : ℕ)) =
      ((k + 3 + r + 1).choose (r + 2) : ℝ) := by
    unfold natWeights
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (binomialWeight (k + 3) r j : ℝ) * ((j + 1 : ℕ) : ℝ))]
    simp_rw [mul_comm (↑(binomialWeight _ _ _) : ℝ)]
    exact_mod_cast sum_weighted_binomialWeight (k + 3) r
  rw [hs, hw, ← finiteGapError_eq] at h
  simpa only [mul_assoc] using h


/-- The gap mass is integrable, homogeneous, and lies between each absolute gap and their sum. -/
theorem gap_defect_mass_properties (r : ℕ) :
    let M := gapDefectMass (L := r + 1)
    ∀ p : Fin (r + 1) → ℝ,
      IntegrableOn (gapDefect p) (Ioi 0) ∧
      (∀ i, |p i| ≤ M p) ∧
      M p ≤ ∑ i, |p i| ∧
      ∀ t : ℝ, M (fun i => t * p i) = |t| * M p := by
  dsimp only
  intro p
  exact ⟨gapDefect_integrableOn p, fun i => (gapDefectMass_bounds p i).1,
    (gapDefectMass_bounds p 0).2, gapDefectMass_scale p⟩

end D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError

