/- GID: D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw
   mirror-E: none(waiver:source-bound-probability-proof)
   anchors: []
   utility: none
   digest: Exponentiated exponential races give max-stable copula laws and their Kendall readout. -/

import D5.S3.Analytic.Probability.ExtremeValueCopula.ExponentialRace
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace C2Kendall

variable {n : ℕ} (a b : Fin (n + 1) → ℝ)

/-- Uniform coordinates obtained by exponentiating the negative race scores. -/
noncomputable def observation (e : Fin (n + 1) → ℝ) : ℝ × ℝ :=
  (Real.exp (-score a e), Real.exp (-score b e))

theorem measurable_observation : Measurable (observation a b) :=
  (Real.continuous_exp.measurable.comp (measurable_score a).neg).prodMk
    (Real.continuous_exp.measurable.comp (measurable_score b).neg)

noncomputable def copulaLaw : Measure (ℝ × ℝ) :=
  (clockLaw (n + 1)).map (observation a b)

instance : IsProbabilityMeasure (copulaLaw a b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_observation a b).aemeasurable).2 inferInstance

noncomputable def copulaCDF (u v : ℝ) : ℝ :=
  (copulaLaw a b (Iic u ×ˢ Iic v)).toReal

private theorem score_ge_iff (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (e : Fin (n + 1) → ℝ) (x : ℝ) :
    x ≤ score a e ↔ ∀ i, a i * x ≤ e i := by
  constructor
  · intro h i
    simpa [mul_comm] using (le_div_iff₀ (ha i)).1 (h.trans (score_le a e i))
  · intro h
    obtain ⟨i, hi⟩ := score_attained a e
    rw [hi, le_div_iff₀ (ha i), mul_comm]
    exact h i

theorem cdf_log_formula (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {u v : ℝ} (hu : u ∈ Ioc 0 1) (hv : v ∈ Ioc 0 1) :
    copulaCDF a b u v =
      Real.exp (-∑ i, max (a i * (-Real.log u)) (b i * (-Real.log v))) := by
  have he : observation a b ⁻¹' (Iic u ×ˢ Iic v) =
      {e | ∀ i, a i * (-Real.log u) ≤ e i ∧ b i * (-Real.log v) ≤ e i} := by
    ext e
    change (Real.exp (-score a e) ≤ u ∧ Real.exp (-score b e) ≤ v) ↔
      ∀ i, a i * (-Real.log u) ≤ e i ∧ b i * (-Real.log v) ≤ e i
    rw [← Real.le_log_iff_exp_le hu.1, ← Real.le_log_iff_exp_le hv.1, forall_and]
    constructor
    · rintro ⟨hua, hvb⟩
      constructor
      · apply (score_ge_iff a ha e (-Real.log u)).1
        linarith
      · apply (score_ge_iff b hb e (-Real.log v)).1
        linarith
    · intro h
      constructor
      · have hs := (score_ge_iff a ha e (-Real.log u)).2 h.1
        linarith
      · have hs := (score_ge_iff b hb e (-Real.log v)).2 h.2
        linarith
  rw [copulaCDF, copulaLaw, Measure.map_apply (measurable_observation a b)
    (measurableSet_Iic.prod measurableSet_Iic), he, clockLaw_joint_tail]
  · exact ENNReal.toReal_ofReal (Real.exp_pos _).le
  · intro i
    exact (mul_nonneg (ha i).le (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2))).trans
      (le_max_left _ _)

theorem cdf_zero_left {u v : ℝ} (hu : u ≤ 0) : copulaCDF a b u v = 0 := by
  rw [copulaCDF, copulaLaw,
    Measure.map_apply (measurable_observation a b) (measurableSet_Iic.prod measurableSet_Iic)]
  suffices he : observation a b ⁻¹' (Iic u ×ˢ Iic v) = ∅ by rw [he, measure_empty, ENNReal.toReal_zero]
  exact Set.eq_empty_iff_forall_notMem.2 fun e h ↦ (Real.exp_pos _).not_ge (h.1.trans hu)

theorem cdf_zero_right {u v : ℝ} (hv : v ≤ 0) : copulaCDF a b u v = 0 := by
  rw [copulaCDF, copulaLaw,
    Measure.map_apply (measurable_observation a b) (measurableSet_Iic.prod measurableSet_Iic)]
  suffices he : observation a b ⁻¹' (Iic u ×ˢ Iic v) = ∅ by rw [he, measure_empty, ENNReal.toReal_zero]
  exact Set.eq_empty_iff_forall_notMem.2 fun e h ↦ (Real.exp_pos _).not_ge (h.2.trans hv)

theorem max_stable (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {u v r : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hr : 0 < r) :
    copulaCDF a b (u ^ r) (v ^ r) = (copulaCDF a b u v) ^ r := by
  obtain hu0 | rfl := hu.1.lt_or_eq
  · obtain hv0 | rfl := hv.1.lt_or_eq
    · rw [cdf_log_formula a b ha hb
          ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_le_one hu.1 hu.2 hr.le⟩
          ⟨Real.rpow_pos_of_pos hv0 _, Real.rpow_le_one hv.1 hv.2 hr.le⟩,
        cdf_log_formula a b ha hb ⟨hu0, hu.2⟩ ⟨hv0, hv.2⟩, ← Real.exp_mul]
      congr 1
      simp_rw [Real.log_rpow hu0, Real.log_rpow hv0,
        show ∀ x y z : ℝ, x * -(y * z) = (x * -z) * y by intros; ring,
        ← max_mul_of_nonneg _ _ hr.le, ← Finset.sum_mul, neg_mul]
    · rw [Real.zero_rpow hr.ne', cdf_zero_right a b le_rfl, cdf_zero_right a b le_rfl,
        Real.zero_rpow hr.ne']
  · rw [Real.zero_rpow hr.ne', cdf_zero_left a b le_rfl, cdf_zero_left a b le_rfl,
      Real.zero_rpow hr.ne']

theorem cdf_left (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsa : ∑ i, a i = 1) {u : ℝ} (hu : u ∈ Icc 0 1) :
    copulaCDF a b u 1 = u := by
  obtain hu0 | rfl := hu.1.lt_or_eq
  · rw [cdf_log_formula a b ha hb ⟨hu0, hu.2⟩ (by simp)]
    simp only [Real.log_one, neg_zero, mul_zero]
    simp_rw [max_eq_left (mul_nonneg (ha _).le (neg_nonneg.mpr (Real.log_nonpos hu.1 hu.2)))]
    rw [← Finset.sum_mul, hsa, one_mul, neg_neg, Real.exp_log hu0]
  · exact cdf_zero_left a b le_rfl

theorem cdf_right (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsb : ∑ i, b i = 1) {v : ℝ} (hv : v ∈ Icc 0 1) :
    copulaCDF a b 1 v = v := by
  obtain hv0 | rfl := hv.1.lt_or_eq
  · rw [cdf_log_formula a b ha hb (by simp) ⟨hv0, hv.2⟩]
    simp only [Real.log_one, neg_zero, mul_zero]
    simp_rw [max_eq_right (mul_nonneg (hb _).le (neg_nonneg.mpr (Real.log_nonpos hv.1 hv.2)))]
    rw [← Finset.sum_mul, hsb, one_mul, neg_neg, Real.exp_log hv0]
  · exact cdf_zero_right a b le_rfl

def concordance : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {z | (z.1.1 < z.2.1 ∧ z.1.2 < z.2.2) ∨ (z.2.1 < z.1.1 ∧ z.2.2 < z.1.2)}

def discordance : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {z | (z.1.1 < z.2.1 ∧ z.2.2 < z.1.2) ∨ (z.2.1 < z.1.1 ∧ z.1.2 < z.2.2)}

private theorem measurableSet_concordance : MeasurableSet concordance := by
  have h₁ : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 < z.2.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h₂ : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 < z.2.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h₃ : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 < z.1.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h₄ : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.2 < z.1.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact (h₁.inter h₂).union (h₃.inter h₄)

private theorem measurableSet_discordance : MeasurableSet discordance := by
  have h₁ : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 < z.2.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h₂ : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 < z.2.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h₃ : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 < z.1.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h₄ : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.2 < z.1.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact (h₁.inter h₄).union (h₃.inter h₂)

private theorem ae_score_copy_ne (ha : ∀ i, 0 < a i) :
    ∀ᵐ z ∂(clockLaw (n + 1)).prod (clockLaw (n + 1)), score a z.1 ≠ score a z.2 := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hall (i j : Fin (n + 1)) : ∀ᵐ z ∂(clockLaw (n + 1)).prod (clockLaw (n + 1)),
      z.1 i / a i ≠ z.2 j / a j := by
    have hi := measurePreserving_eval (μ := fun _ : Fin (n + 1) ↦ expMeasure 1) i
    have hj := measurePreserving_eval (μ := fun _ : Fin (n + 1) ↦ expMeasure 1) j
    exact (hi.prod hj).quasiMeasurePreserving.ae (ae_scaled_pair_ne (ha j))
  have h : ∀ᵐ z ∂(clockLaw (n + 1)).prod (clockLaw (n + 1)),
      ∀ i j, z.1 i / a i ≠ z.2 j / a j := by
    simpa only [ae_all_iff] using hall
  filter_upwards [h] with z hz
  rw [score_winner a z.1, score_winner a z.2]
  exact hz _ _

/-- Kendall tau as the concordance probability minus the discordance probability. -/
noncomputable def kendallTau (μ : Measure (ℝ × ℝ)) : ℝ :=
  ((μ.prod μ) concordance).toReal - ((μ.prod μ) discordance).toReal

theorem kendallTau_eq_clock (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    kendallTau (copulaLaw a b) = kendallClock a b := by
  have hcon : Prod.map (observation a b) (observation a b) ⁻¹' concordance =
      concordant a b := by
    ext z
    simp only [concordance, concordant, mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd,
      observation, Real.exp_lt_exp, neg_lt_neg_iff]
    tauto
  let μ := clockLaw (n + 1)
  have hcomp : Prod.map (observation a b) (observation a b) ⁻¹' discordance
      =ᵐ[μ.prod μ] (concordant a b)ᶜ := by
    filter_upwards [ae_score_copy_ne a ha, ae_score_copy_ne b hb] with z hza hzb
    apply propext
    simp only [discordance, concordant, mem_preimage, mem_compl_iff, mem_ofPred_eq,
      Prod.map_fst, Prod.map_snd, observation, Real.exp_lt_exp, neg_lt_neg_iff]
    rcases hza.lt_or_gt with h | h <;> rcases hzb.lt_or_gt with k | k <;>
      simp [h, k, not_lt_of_gt h, not_lt_of_gt k]
  have hmc : MeasurableSet (concordant a b) :=
    hcon ▸ measurableSet_concordance.preimage
      ((measurable_observation a b).prodMap (measurable_observation a b))
  have hμ : (μ.prod μ) (concordant a b) + (μ.prod μ) (concordant a b)ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hmc.compl, union_compl_self, measure_univ]
  have hreal : ((μ.prod μ) (concordant a b)).toReal +
      ((μ.prod μ) (concordant a b)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hμ, ENNReal.toReal_one]
  have hm := measurable_observation a b
  rw [kendallTau, copulaLaw, Measure.map_prod_map _ _ hm hm,
    Measure.map_apply (hm.prodMap hm) measurableSet_concordance,
    Measure.map_apply (hm.prodMap hm) measurableSet_discordance, hcon, measure_congr hcomp, kendallClock]
  change _ = 2 * ((μ.prod μ) (concordant a b)).toReal - 1
  linarith

end C2Kendall

end
