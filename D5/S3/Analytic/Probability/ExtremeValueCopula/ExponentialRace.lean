/- GID: D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace
   mirror-E: none(waiver:source-bound-probability-proof)
   anchors: []
   utility: none
   digest: Positive exponential races give joint tails and exact signed concordance. -/

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace C2Kendall

private theorem exp_atomless (r : ℝ) : NullSingletonClass (expMeasure r) := by
  unfold expMeasure gammaMeasure
  infer_instance

private theorem exp_tail {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Ici x) = ENNReal.ofReal (Real.exp (-(r * max x 0))) := by
  let := isProbabilityMeasure_expMeasure hr
  let := exp_atomless r
  rw [← measure_congr Ioi_ae_eq_Ici, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _)]
  have hc := cdf_expMeasure_eq hr x
  rw [cdf_eq_real, measureReal_def] at hc
  have hv : expMeasure r (Iic x) = ENNReal.ofReal (if 0 ≤ x then
      1 - Real.exp (-(r * x)) else 0) := by
    rw [← hc, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measure_univ, hv, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, max_eq_right (le_of_not_ge hx)]
  · split_ifs with hx
    · apply sub_nonneg.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hx))
    · exact le_rfl

noncomputable def clockLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ expMeasure 1

instance (n : ℕ) : IsProbabilityMeasure (clockLaw n) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  unfold clockLaw
  infer_instance

/-- The joint survival event for the two scaled minima. -/
theorem clockLaw_joint_tail {n : ℕ} (a b : Fin n → ℝ) {x y : ℝ}
    (h : ∀ i, 0 ≤ max (a i * x) (b i * y)) :
    clockLaw n {e | ∀ i, a i * x ≤ e i ∧ b i * y ≤ e i} =
      ENNReal.ofReal (Real.exp (-(∑ i, max (a i * x) (b i * y)))) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have he : {e : Fin n → ℝ | ∀ i, a i * x ≤ e i ∧ b i * y ≤ e i} =
      Set.pi univ (fun i ↦ Ici (max (a i * x) (b i * y))) := by
    ext e
    simp only [Set.mem_ofPred, Set.mem_pi, mem_univ, true_implies, mem_Ici, max_le_iff]
  rw [he, clockLaw, Measure.pi_pi]
  simp_rw [exp_tail (r := 1) zero_lt_one, max_eq_left (h _), one_mul]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
    ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Tilting one rate-one clock by an exponential weight. -/
private theorem exp_one_lintegral_exp {k : ℝ} (hk : 0 ≤ k) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-(k * t))) ∂expMeasure 1) =
      ENNReal.ofReal (1 / (1 + k)) := by
  change (∫⁻ t, ENNReal.ofReal (Real.exp (-(k * t)))
    ∂(volume.withDensity (exponentialPDF 1))) = _
  have hm (r : ℝ) : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ (hm 1) (by fun_prop)]
  have hp : 0 < 1 + k := by linarith
  have hf : (fun t ↦ exponentialPDF 1 t * ENNReal.ofReal (Real.exp (-(k * t)))) =
      fun t ↦ ENNReal.ofReal (1 / (1 + k)) * exponentialPDF (1 + k) t := by
    funext t
    by_cases ht : 0 ≤ t
    · rw [exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_mul, one_mul, ← Real.exp_add]
      have he : -t + -(k * t) = -((1 + k) * t) := by ring
      rw [he]
      field_simp
    · rw [exponentialPDF_of_neg (lt_of_not_ge ht), exponentialPDF_of_neg (lt_of_not_ge ht),
        zero_mul, mul_zero]
  simp_rw [Pi.mul_def]
  rw [hf, lintegral_const_mul _ (hm _), lintegral_exponentialPDF_eq_one hp, mul_one]

/-- A specified clock minimizes both scaled coordinates. -/
def commonWinner {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {e | ∀ j, (a j / a i) * e i ≤ e j ∧ (b j / b i) * e i ≤ e j}

private theorem measurableSet_commonWinner {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (commonWinner a b i) := by
  have he : commonWinner a b i = ⋂ j : Fin n,
      {e | (a j / a i) * e i ≤ e j} ∩ {e | (b j / b i) * e i ≤ e j} := by
    ext e
    simp [commonWinner]
  rw [he]
  exact MeasurableSet.iInter fun j ↦ (measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

theorem commonWinner_formula {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : Fin (n + 1)) :
    clockLaw (n + 1) (commonWinner a b i) =
      ENNReal.ofReal (1 / (1 + ∑ j : Fin n,
        max (a (i.succAbove j) / a i) (b (i.succAbove j) / b i))) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have he : MeasurePreserving e (clockLaw (n + 1)) ((expMeasure 1).prod (clockLaw n)) :=
    measurePreserving_piFinSuccAbove (fun _ ↦ expMeasure 1) i
  have hpre : (expMeasure 1).prod (clockLaw n) (e.symm ⁻¹' commonWinner a b i) =
      clockLaw (n + 1) (commonWinner a b i) :=
    he.symm.measure_preimage (measurableSet_commonWinner a b i).nullMeasurableSet
  rw [← hpre, Measure.prod_apply (e.symm.measurable (measurableSet_commonWinner a b i))]
  let c : Fin n → ℝ := fun j ↦ max (a (i.succAbove j) / a i) (b (i.succAbove j) / b i)
  have hc : ∀ j, 0 ≤ c j := fun j ↦
    (div_pos (ha _) (ha _)).le.trans (le_max_left _ _)
  have ht : ∀ᵐ t ∂expMeasure 1, 0 ≤ t := by
    rw [ae_iff]
    simp_rw [not_le]
    change expMeasure 1 (Iio 0) = 0
    change volume.withDensity (exponentialPDF 1) (Iio 0) = 0
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have hf : ∀ᵐ t ∂expMeasure 1,
      clockLaw n (Prod.mk t ⁻¹' (e.symm ⁻¹' commonWinner a b i)) =
        ENNReal.ofReal (Real.exp (-((∑ j, c j) * t))) := by
    filter_upwards [ht] with t ht
    have hs : Prod.mk t ⁻¹' (e.symm ⁻¹' commonWinner a b i) =
        Set.pi univ (fun j ↦ Ici (c j * t)) := by
      ext f
      simp only [mem_preimage, commonWinner, mem_ofPred_eq, mem_pi, mem_univ,
        true_implies, mem_Ici]
      rw [i.forall_iff_succAbove]
      simp [e, div_self (ha i).ne', div_self (hb i).ne', c,
        max_mul_of_nonneg _ _ ht]
    rw [hs, clockLaw, Measure.pi_pi]
    simp_rw [exp_tail (r := 1) zero_lt_one, max_eq_left (mul_nonneg (hc _) ht), one_mul]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (Real.exp_pos _).le),
      ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [lintegral_congr_ae hf]
  exact exp_one_lintegral_exp (Finset.sum_nonneg fun j _ ↦ hc j)

/-- The half-weights of the two possible winning copies. -/
noncomputable def fairBit : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

open scoped Classical in
private theorem fairBit_apply {s : Set Bool} (hs : MeasurableSet s) :
    fairBit s = (if true ∈ s then 1 / 2 else 0) + (if false ∈ s then 1 / 2 else 0) := by
  classical
  by_cases h₁ : true ∈ s <;> by_cases h₂ : false ∈ s <;>
    simp [fairBit, Measure.dirac_apply' _ hs, h₁, h₂]

instance : IsProbabilityMeasure fairBit := by
  constructor
  rw [fairBit_apply MeasurableSet.univ]
  simp only [mem_univ, ite_true]
  exact ENNReal.add_halves 1

/-- Record the pooled exponential clock and the copy providing its minimum. -/
noncomputable def pool (z : ℝ × ℝ) : ℝ × Bool :=
  (min z.1 z.2, decide (z.1 ≤ z.2))

private theorem measurable_pool : Measurable pool := by
  unfold pool
  apply (measurable_fst.min measurable_snd).prodMk
  have h : MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hb : (fun z : ℝ × ℝ ↦ decide (z.1 ≤ z.2)) =
      Set.piecewise {z : ℝ × ℝ | z.1 ≤ z.2} (fun _ ↦ true) (fun _ ↦ false) := by
    funext z
    by_cases hz : z.1 ≤ z.2 <;> simp [Set.piecewise, hz]
  rw [hb]
  exact measurable_const.piecewise h measurable_const

private theorem half_exp_two {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ t in s, ENNReal.ofReal (Real.exp (-(max t 0))) ∂expMeasure 1) =
      (1 / 2 : ℝ≥0∞) * expMeasure 2 s := by
  change (∫⁻ t in s, ENNReal.ofReal (Real.exp (-(max t 0)))
    ∂(volume.withDensity (exponentialPDF 1))) =
      (1 / 2 : ℝ≥0∞) * volume.withDensity (exponentialPDF 2) s
  have hm (r : ℝ) : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _ (hm 1) (by fun_prop),
    withDensity_apply _ hs, ← lintegral_const_mul _ (hm 2)]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_def]
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht,
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [one_mul]
    rw [← Real.exp_add]
    rw [show -t + -t = -(2 * t) by ring]
    ring
  · simp [exponentialPDF_of_neg (r := 1) (lt_of_not_ge ht),
      exponentialPDF_of_neg (r := 2) (lt_of_not_ge ht)]

private theorem pool_measurePreserving :
    MeasurePreserving pool ((expMeasure 1).prod (expMeasure 1))
      ((expMeasure 2).prod fairBit) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let := isProbabilityMeasure_expMeasure (r := 2) (by norm_num)
  let := exp_atomless 1
  refine ⟨measurable_pool, ?_⟩
  let μ := (expMeasure 1).prod (expMeasure 1)
  change μ.map pool = _
  let : IsProbabilityMeasure (μ.map pool) := inferInstance
  apply Measure.ext_prod
  intro s t hs ht
  let left : Set (ℝ × ℝ) := {z | z.1 ∈ s ∧ z.1 ≤ z.2}
  let right : Set (ℝ × ℝ) := {z | z.2 ∈ s ∧ z.2 < z.1}
  have hl : MeasurableSet left := (measurable_fst hs).inter
    (measurableSet_le measurable_fst measurable_snd)
  have hr : MeasurableSet right := (measurable_snd hs).inter
    (measurableSet_lt measurable_snd measurable_fst)
  have hml : μ left = (1 / 2 : ℝ≥0∞) * expMeasure 2 s := by
    rw [Measure.prod_apply hl, ← half_exp_two hs, ← lintegral_indicator hs]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      change expMeasure 1 {y | x ∈ s ∧ x ≤ y} = _
      simp only [hx, true_and]
      change expMeasure 1 (Ici x) = _
      simpa only [one_mul] using exp_tail (r := 1) zero_lt_one x
    · simp [left, hx]
  have hmr : μ right = (1 / 2 : ℝ≥0∞) * expMeasure 2 s := by
    rw [Measure.prod_apply_symm hr, ← half_exp_two hs, ← lintegral_indicator hs]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]
      change expMeasure 1 {x | y ∈ s ∧ y < x} = _
      simp only [hy, true_and]
      rw [show {x : ℝ | y < x} = Ioi y by rfl, measure_congr Ioi_ae_eq_Ici]
      simpa only [one_mul] using exp_tail (r := 1) zero_lt_one y
    · simp [right, hy]
  classical
  have he : pool ⁻¹' (s ×ˢ t) =
      (if true ∈ t then left else ∅) ∪ (if false ∈ t then right else ∅) := by
    ext z
    by_cases hz : z.1 ≤ z.2
    · have hn : ¬ z.2 < z.1 := not_lt_of_ge hz
      by_cases h₁ : true ∈ t <;> by_cases h₂ : false ∈ t <;>
        simp [pool, left, right, hz, hn, h₁, h₂]
    · have hp := lt_of_not_ge hz
      by_cases h₁ : true ∈ t <;> by_cases h₂ : false ∈ t <;>
        simp [pool, left, right, hz, hp, min_eq_right hp.le, h₁, h₂]
  have hd : Disjoint left right := by
    rw [Set.disjoint_left]
    exact fun z h₁ h₂ ↦ h₂.2.not_ge h₁.2
  rw [Measure.map_apply measurable_pool (hs.prod ht), he, Measure.prod_prod, fairBit_apply ht]
  by_cases h₁ : true ∈ t <;> by_cases h₂ : false ∈ t <;>
    simp [h₁, h₂, hml, hmr, measure_union hd hr, add_mul, mul_comm]

/-- The pooled time vector and the winning-copy labels have a product law. -/
private theorem pool_vector_measurePreserving (n : ℕ) :
    MeasurePreserving
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ((fun i ↦ (pool (z.1 i, z.2 i)).1), (fun i ↦ (pool (z.1 i, z.2 i)).2)))
      ((clockLaw n).prod (clockLaw n))
      ((Measure.pi (fun _ : Fin n ↦ expMeasure 2)).prod
        (Measure.pi (fun _ : Fin n ↦ fairBit))) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let := isProbabilityMeasure_expMeasure (r := 2) (by norm_num)
  exact (measurePreserving_arrowProdEquivProdArrow ℝ Bool (Fin n)
    (fun _ ↦ expMeasure 2) (fun _ ↦ fairBit)).comp
      ((measurePreserving_pi _ _ fun _ : Fin n ↦ pool_measurePreserving).comp
        ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
          (fun _ ↦ expMeasure 1) (fun _ ↦ expMeasure 1)).symm _))

private theorem exp_Iic {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0) := by
  let := isProbabilityMeasure_expMeasure hr
  rw [← cdf_expMeasure_eq hr x, cdf_eq_real, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The pooled clocks can be scaled back to rate one without changing the winners. -/
private theorem scale_pool_measurePreserving :
    MeasurePreserving (fun t : ℝ ↦ 2 * t) (expMeasure 2) (expMeasure 1) := by
  let := isProbabilityMeasure_expMeasure (r := 2) (by norm_num)
  refine ⟨by fun_prop, Measure.ext_of_Iic _ _ fun x ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have h : (fun t : ℝ ↦ 2 * t) ⁻¹' Iic x = Iic (x / 2) := by
    ext t
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [h, exp_Iic (by norm_num), exp_Iic zero_lt_one]
  rw [show 2 * (x / 2) = x by ring]
  by_cases hx : 0 ≤ x
  · simp [hx, show 0 ≤ x / 2 by linarith]
  · simp [hx, show ¬ 0 ≤ x / 2 by intro h; apply hx; linarith]

/-- Joint law of rate-one rescaled pooled times and independent fair labels. -/
private theorem scaled_pool_vector_measurePreserving (n : ℕ) :
    MeasurePreserving
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ((fun i ↦ 2 * (pool (z.1 i, z.2 i)).1), (fun i ↦ (pool (z.1 i, z.2 i)).2)))
      ((clockLaw n).prod (clockLaw n))
      ((clockLaw n).prod (Measure.pi (fun _ : Fin n ↦ fairBit))) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let := isProbabilityMeasure_expMeasure (r := 2) (by norm_num)
  have h := (measurePreserving_pi (fun _ : Fin n ↦ expMeasure 2)
    (fun _ : Fin n ↦ expMeasure 1) fun _ ↦ scale_pool_measurePreserving).prod
    (MeasurePreserving.id (Measure.pi (fun _ : Fin n ↦ fairBit)))
  exact h.comp (pool_vector_measurePreserving n)

theorem ae_scaled_pair_ne {a b : ℝ} (hb : 0 < b) :
    ∀ᵐ z ∂(expMeasure 1).prod (expMeasure 1), z.1 / a ≠ z.2 / b := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let := exp_atomless 1
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 / a = z.2 / b} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  refine (Measure.ae_prod_iff_ae_ae hm.compl).2 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [ae_iff]
  have h : {y : ℝ | ¬ x / a ≠ y / b} = {x / a * b} := by
    ext y
    simp only [mem_ofPred_eq, not_not, mem_singleton_iff]
    rw [show (x / a = y / b) ↔ (y / b = x / a) from eq_comm, div_eq_iff hb.ne']
  change expMeasure 1 {y | ¬ x / a ≠ y / b} = 0
  rw [h, measure_singleton]

private theorem ae_scaled_clock_ne {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ᵐ e ∂clockLaw (n + 1), ∀ i j, i ≠ j → e i / a i ≠ e j / a j := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · simp [hij]
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure 1) i
  have heval := measurePreserving_eval (μ := fun _ : Fin n ↦ expMeasure 1) k
  have hpair := ((MeasurePreserving.id (expMeasure 1)).prod heval).comp hsplit
  exact (hpair.quasiMeasurePreserving.ae (ae_scaled_pair_ne (ha _))).mono
    fun _ h _ ↦ h

/-- Ties between copies of a single clock have zero probability. -/
private theorem ae_copy_clock_ne (n : ℕ) :
    ∀ᵐ z ∂(clockLaw n).prod (clockLaw n), ∀ i, z.1 i ≠ z.2 i := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [ae_all_iff]
  intro i
  have heval := measurePreserving_eval (μ := fun _ : Fin n ↦ expMeasure 1) i
  exact (heval.prod heval).quasiMeasurePreserving.ae
    (by simpa using (ae_scaled_pair_ne (a := 1) (b := 1) zero_lt_one))

/-- The least scaled clock. -/
noncomputable def score {n : ℕ} (a e : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ e i / a i

theorem score_le {n : ℕ} (a e : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    score a e ≤ e i / a i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem score_attained {n : ℕ} (a e : Fin (n + 1) → ℝ) :
    ∃ i, score a e = e i / a i := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty (fun i ↦ e i / a i)
  exact ⟨i, hi⟩

theorem measurable_score {n : ℕ} (a : Fin (n + 1) → ℝ) : Measurable (score a) := by
  unfold score
  have h (i : Fin (n + 1)) : Continuous (fun e : Fin (n + 1) → ℝ ↦ e i / a i) :=
    (continuous_apply i).div_const _
  exact (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ h i).measurable

/-- A measurable index minimizing the scaled clock, with a fixed tie convention. -/
noncomputable def winner {n : ℕ} (a e : Fin (n + 1) → ℝ) : Fin (n + 1) := by
  classical
  exact (Finset.univ.filter fun i ↦ score a e = e i / a i).min' (by
    obtain ⟨i, hi⟩ := score_attained a e
    exact ⟨i, by simp [hi]⟩)

theorem score_winner {n : ℕ} (a e : Fin (n + 1) → ℝ) :
    score a e = e (winner a e) / a (winner a e) := by
  classical
  unfold winner
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter
    fun i : Fin (n + 1) ↦ score a e = e i / a i) _)).2

private theorem measurable_winner {n : ℕ} (a : Fin (n + 1) → ℝ) :
    Measurable (winner a) := by
  classical
  refine measurable_to_countable' (f := winner a) ?_
  intro (i : Fin (n + 1))
  have he : winner a ⁻¹' {i} =
      {e | score a e = e i / a i} ∩
        ⋂ j : Fin (n + 1), {e | j < i → score a e ≠ e j / a j} := by
    ext e
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro rfl
      refine ⟨score_winner a e, fun j hj heq ↦ ?_⟩
      have h := Finset.min'_le (Finset.univ.filter fun k ↦ score a e = e k / a k) j
        (by simp [heq])
      exact (not_le_of_gt hj) h
    · rintro ⟨hi, hmin⟩
      have hle : winner a e ≤ i := Finset.min'_le (Finset.univ.filter fun j ↦ score a e = e j / a j) i (by simp [hi])
      exact le_antisymm hle (le_of_not_gt fun h ↦ hmin _ h (score_winner a e))
  rw [he]
  have hm (j : Fin (n + 1)) : MeasurableSet {e | score a e = e j / a j} :=
    measurableSet_eq_fun (measurable_score a) ((measurable_pi_apply j).div_const _)
  refine (hm i).inter (MeasurableSet.iInter fun j ↦ ?_)
  by_cases h : j < i
  · have he : {e | j < i → score a e ≠ e j / a j} =
        {e | score a e = e j / a j}ᶜ := by
      ext e
      simp [h]
    exact he ▸ (hm j).compl
  · simp [h]

def concordant {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
  {z | (score a z.1 < score a z.2 ∧ score b z.1 < score b z.2) ∨
       (score a z.2 < score a z.1 ∧ score b z.2 < score b z.1)}

def labelAgree {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → Bool)) :=
  {z | z.2 (winner a z.1) = z.2 (winner b z.1)}

private theorem measurableSet_labelAgree {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    MeasurableSet (labelAgree a b) := by
  have hm (w : Fin (n + 1) → ℝ) :
      Measurable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Bool) ↦
        z.2 (winner w z.1)) := by
    refine measurable_to_countable' fun l ↦ ?_
    have h : (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Bool) ↦
        z.2 (winner w z.1)) ⁻¹' {l} = ⋃ i : Fin (n + 1),
        {z | winner w z.1 = i} ∩ {z | z.2 i = l} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hi, hl⟩ ↦ hi ▸ hl⟩
    rw [h]
    exact MeasurableSet.iUnion fun i ↦
      (measurableSet_eq_fun ((measurable_winner w).comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const)
  exact measurableSet_eq_fun (hm a) (hm b)

private theorem score_lt_iff_label {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (x y : Fin (n + 1) → ℝ) (ht : ∀ i, x i ≠ y i)
    (hw : ∀ i j, i ≠ j → (2 * min (x i) (y i)) / a i ≠ (2 * min (x j) (y j)) / a j) :
    let i := winner a (fun i ↦ 2 * min (x i) (y i))
    (score a x < score a y ↔ x i ≤ y i) ∧ (score a y < score a x ↔ y i < x i) := by
  let m := fun j ↦ 2 * min (x j) (y j)
  let i := winner a m
  change (score a x < score a y ↔ x i ≤ y i) ∧ (score a y < score a x ↔ y i < x i)
  have hmin (j : Fin (n + 1)) : min (x i) (y i) / a i ≤ min (x j) (y j) / a j := by
    have h := score_le a m j
    rw [score_winner] at h
    change m i / a i ≤ m j / a j at h
    simp only [m, mul_div_assoc] at h
    linarith
  have hstrict (j : Fin (n + 1)) (hj : i ≠ j) :
      min (x i) (y i) / a i < min (x j) (y j) / a j := by
    refine lt_of_le_of_ne (hmin j) fun h ↦ hw i j hj ?_
    simpa only [mul_div_assoc] using congrArg (fun t : ℝ ↦ 2 * t) h
  by_cases hxy : x i ≤ y i
  · obtain ⟨j, hj⟩ := score_attained a y
    have h : score a x < score a y := by
      apply (score_le a x i).trans_lt
      rw [hj]
      by_cases hij : i = j
      · rw [← hij]
        exact div_lt_div_of_pos_right (lt_of_le_of_ne hxy (ht i)) (ha i)
      · rw [← min_eq_left hxy]
        exact (hstrict j hij).trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (ha j).le)
    simp [h, hxy, not_lt_of_ge hxy, not_lt_of_ge h.le]
  · have hyx := lt_of_not_ge hxy
    obtain ⟨j, hj⟩ := score_attained a x
    have h : score a y < score a x := by
      apply (score_le a y i).trans_lt
      rw [hj]
      by_cases hij : i = j
      · rw [← hij]
        exact div_lt_div_of_pos_right hyx (ha i)
      · rw [← min_eq_right hyx.le]
        exact (hstrict j hij).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (ha j).le)
    simp [h, hxy, hyx, not_lt_of_ge h.le]

/-- Pull the two-copy concordance event back from equality of the selected labels. -/
private theorem concordant_measure_labelAgree {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ((clockLaw (n + 1)).prod (clockLaw (n + 1))) (concordant a b) =
      ((clockLaw (n + 1)).prod (Measure.pi fun _ : Fin (n + 1) ↦ fairBit)) (labelAgree a b) := by
  let law := scaled_pool_vector_measurePreserving (n + 1)
  rw [← law.measure_preimage (measurableSet_labelAgree a b).nullMeasurableSet]
  apply measure_congr
  have h := Measure.quasiMeasurePreserving_fst (μ := clockLaw (n + 1))
    (ν := Measure.pi fun _ : Fin (n + 1) ↦ fairBit)
  have ha' := law.quasiMeasurePreserving.ae (h.ae (ae_scaled_clock_ne a ha))
  have hb' := law.quasiMeasurePreserving.ae (h.ae (ae_scaled_clock_ne b hb))
  filter_upwards [ha', hb', ae_copy_clock_ne (n + 1)] with z hza hzb hzt
  have hx := score_lt_iff_label a ha z.1 z.2 hzt hza
  have hy := score_lt_iff_label b hb z.1 z.2 hzt hzb
  simp only [concordant, labelAgree, pool, mem_ofPred_eq, mem_preimage]
  rw [hx.1, hy.1, hx.2, hy.2]
  simp only [decide_eq_decide]
  apply propext
  simp only [← not_le]
  tauto

private theorem fairBit_singleton (b : Bool) : fairBit {b} = 1 / 2 := by
  rw [fairBit_apply (measurableSet_singleton _)]
  cases b <;> simp

private theorem labels_eq_probability {n : ℕ} (i j : Fin n) :
    (Measure.pi fun _ : Fin n ↦ fairBit) {l | l i = l j} =
      if i = j then 1 else 1 / 2 := by
  classical
  by_cases h : i = j
  · subst j
    simp
  rw [ite_eq_right h]
  let both (b : Bool) : Set (Fin n → Bool) := {l | l i = b ∧ l j = b}
  have hm (b : Bool) : MeasurableSet (both b) :=
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
  have hv (b : Bool) : (Measure.pi fun _ : Fin n ↦ fairBit) (both b) =
      (1 / 2) * (1 / 2) := by
    have he : both b = (({i, j} : Finset (Fin n)) : Set (Fin n)).pi (fun _ ↦ {b}) := by
      ext l
      simp [both]
    rw [he, Measure.pi_pi_finset, Finset.prod_pair h]
    simp [fairBit_singleton]
  have hset : {l : Fin n → Bool | l i = l j} = both true ∪ both false := by
    ext l
    change (l i = l j) ↔ (l i = true ∧ l j = true) ∨ (l i = false ∧ l j = false)
    cases l i <;> cases l j <;> decide
  have hd : Disjoint (both true) (both false) := by
    rw [Set.disjoint_left]
    exact fun l hl hr ↦ Bool.noConfusion (hl.1.symm.trans hr.1)
  rw [hset, measure_union hd (hm false), hv true, hv false, ← add_mul]
  rw [ENNReal.add_halves 1, one_mul]

/-- The probability of concordance is the probability of a shared winner, plus
one half of the probability of distinct winners. -/
private theorem concordant_measure_formula {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    let shared : Set (Fin (n + 1) → ℝ) := {e | winner a e = winner b e}
    ((clockLaw (n + 1)).prod (clockLaw (n + 1))) (concordant a b) =
      clockLaw (n + 1) shared + (1 / 2) * clockLaw (n + 1) sharedᶜ := by
  classical
  intro shared
  have hm : MeasurableSet shared := measurableSet_eq_fun (measurable_winner a) (measurable_winner b)
  rw [concordant_measure_labelAgree a b ha hb, Measure.prod_apply (measurableSet_labelAgree a b)]
  have hf (e : Fin (n + 1) → ℝ) :
      (Measure.pi fun _ : Fin (n + 1) ↦ fairBit) (Prod.mk e ⁻¹' labelAgree a b) =
        shared.indicator (fun _ ↦ 1) e + sharedᶜ.indicator (fun _ ↦ 1 / 2) e := by
    change (Measure.pi fun _ : Fin (n + 1) ↦ fairBit) {l | l (winner a e) = l (winner b e)} = _
    rw [labels_eq_probability]
    by_cases h : e ∈ shared
    · rw [indicator_of_mem h, indicator_of_notMem (not_not.mpr h), add_zero, ite_eq_left (show winner a e = winner b e from h)]
    · rw [indicator_of_notMem h, indicator_of_mem h, zero_add, ite_eq_right (show winner a e ≠ winner b e from h)]
  simp_rw [hf]
  rw [lintegral_add_left (measurable_const.indicator hm), lintegral_indicator_const hm,
    lintegral_indicator_const hm.compl, one_mul]

end C2Kendall

end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Function

namespace C2Kendall

variable {n : ℕ} (a b : Fin (n + 1) → ℝ)

/-- The clocks that produce both coordinate minima belong to distinct events
once the first coordinate has a unique minimum. -/
private theorem commonWinner_ae_disjoint (ha : ∀ i, 0 < a i) :
    ∀ᵐ e ∂clockLaw (n + 1), ∀ i j, i ≠ j →
      ¬ (e ∈ commonWinner a b i ∧ e ∈ commonWinner a b j) := by
  filter_upwards [ae_scaled_clock_ne a ha] with e hne i j hij h
  apply hne i j hij
  apply le_antisymm
  · exact (div_le_div_iff₀ (ha i) (ha j)).2 (by
      have hi := (h.1 j).1
      rw [div_mul_eq_mul_div, div_le_iff₀ (ha i)] at hi
      simpa [mul_comm] using hi)
  · exact (div_le_div_iff₀ (ha j) (ha i)).2 (by
      have hj := (h.2 i).1
      rw [div_mul_eq_mul_div, div_le_iff₀ (ha j)] at hj
      simpa [mul_comm] using hj)

private theorem scaled_le_iff (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (e : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    (a j / a i) * e i ≤ e j ↔ e i / a i ≤ e j / a j := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (ha i), div_le_div_iff₀ (ha i) (ha j), mul_comm (a j)]

private theorem sharedWinner_ae_eq (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    {e | winner a e = winner b e} =ᵐ[clockLaw (n + 1)] ⋃ i, commonWinner a b i := by
  filter_upwards [ae_scaled_clock_ne a ha, ae_scaled_clock_ne b hb] with e hna hnb
  simp only [mem_iUnion]
  apply propext
  constructor
  · intro he
    refine ⟨winner a e, fun j ↦ ⟨(scaled_le_iff a ha e _ _).2 ?_,
      (scaled_le_iff b hb e _ _).2 ?_⟩⟩
    · rw [← score_winner a e]
      exact score_le a e j
    · rw [he, ← score_winner b e]
      exact score_le b e j
  · rintro ⟨i, hi⟩
    have hw (c : Fin (n + 1) → ℝ) (hc : ∀ j, 0 < c j)
        (hn : ∀ j k, j ≠ k → e j / c j ≠ e k / c k)
        (hm : ∀ j, (c j / c i) * e i ≤ e j) : winner c e = i := by
      by_contra h
      apply hn _ _ h
      apply le_antisymm
      · rw [← score_winner c e]
        exact score_le c e i
      · exact (scaled_le_iff c hc e i _).1 (hm _)
    exact (hw a ha hna fun j ↦ (hi j).1).trans (hw b hb hnb fun j ↦ (hi j).2).symm

private theorem sharedWinner_measure (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    clockLaw (n + 1) {e | winner a e = winner b e} =
      ∑ i, clockLaw (n + 1) (commonWinner a b i) := by
  rw [measure_congr (sharedWinner_ae_eq a b ha hb)]
  have hdisj : Pairwise (AEDisjoint (clockLaw (n + 1)) on commonWinner a b) := by
    intro i j hij
    change clockLaw (n + 1) (commonWinner a b i ∩ commonWinner a b j) = 0
    have h := (ae_iff (p := fun e ↦ ¬ (e ∈ commonWinner a b i ∧ e ∈ commonWinner a b j))).1
      ((commonWinner_ae_disjoint a b ha).mono (fun e h ↦ h i j hij))
    simpa only [not_not, ← mem_inter_iff, ofPred_mem_eq] using h
  rw [measure_iUnion₀ hdisj (fun i ↦ (measurableSet_commonWinner a b i).nullMeasurableSet),
    tsum_fintype]

/-- Kendall's signed concordance for two independent copies of the clock scores. -/
noncomputable def kendallClock : ℝ :=
  2 * ((clockLaw (n + 1)).prod (clockLaw (n + 1)) (concordant a b)).toReal - 1

theorem kendallClock_eq_sum (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    kendallClock a b = ∑ i, (clockLaw (n + 1) (commonWinner a b i)).toReal := by
  let s : Set (Fin (n + 1) → ℝ) := {e | winner a e = winner b e}
  let μ := clockLaw (n + 1)
  have hs : MeasurableSet s := measurableSet_eq_fun (measurable_winner a) (measurable_winner b)
  have hμ : μ s + μ sᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hs.compl, union_compl_self, measure_univ]
  have hreal : (μ s).toReal + (μ sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hμ, ENNReal.toReal_one]
  have hcon := concordant_measure_formula a b ha hb
  change (μ.prod μ) (concordant a b) = μ s + (1 / 2) * μ sᶜ at hcon
  have half : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num [ENNReal.toReal_div]
  calc
    kendallClock a b = (μ s).toReal := by
      unfold kendallClock
      rw [hcon, ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),
        ENNReal.toReal_mul, half]
      linarith
    _ = ∑ i, (μ (commonWinner a b i)).toReal := by
      rw [show μ s = ∑ i, μ (commonWinner a b i) from sharedWinner_measure a b ha hb,
        ENNReal.toReal_sum]
      exact fun i _ ↦ measure_ne_top _ _

end C2Kendall

end
