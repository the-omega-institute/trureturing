/- GID: D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitFirstOrder
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/ZeroDeficitFirstOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform first-order localization of a summably weighted zero-deficit product. -/

import D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Uniform small-scale localization of products with distinct centers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder

open MeasureTheory Filter Set ProbabilityTheory
open D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
open D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap
open D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail
open D5.S3.Factorization.JordanCototientRecordLimitInfinity (one_sub_prod_le_sum)
open scoped NNReal Topology

private theorem finite_deficit_error (d : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ d i)
    (h₁ : ∀ i, d i ≤ 1) (N : ℕ) :
    let error := (∑ i ∈ Finset.range N, d i) - (1 - ∏ i ∈ Finset.range N, (1 - d i))
    0 ≤ error ∧ error ≤ ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, d i * d j := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hprod₀ : 0 ≤ ∏ i ∈ Finset.range N, (1 - d i) :=
        Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h₁ i)
      have hprod₁ : ∏ i ∈ Finset.range N, (1 - d i) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (h₁ i))
          (fun i _ => sub_le_self 1 (h₀ i))
      have hloss := one_sub_prod_le_sum (Finset.range N) d
        (fun i _ => h₀ i) (fun i _ => h₁ i)
      simp only [Finset.sum_range_succ, Finset.prod_range_succ]
      have hnew : 0 ≤ (1 - ∏ i ∈ Finset.range N, (1 - d i)) * d N :=
        mul_nonneg (sub_nonneg.mpr hprod₁) (h₀ N)
      have hnew' := mul_le_mul_of_nonneg_right hloss (h₀ N)
      rw [Finset.sum_mul] at hnew'
      exact ⟨by nlinarith only [ih.1, hnew], by nlinarith only [ih.2, hnew']⟩

private theorem deficit_unit (m : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    0 ≤ deficit m r u ∧ deficit m r u ≤ 1 := by
  have hd : 0 < 1 + u ^ 2 := by positivity
  have h₀ : 0 ≤ r / (1 + u ^ 2) := div_nonneg hr.1 hd.le
  have h₁ : r / (1 + u ^ 2) ≤ 1 := (div_le_one hd).mpr (by linarith [hr.2, sq_nonneg u])
  unfold deficit
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h₁) (sub_le_self 1 h₀)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr h₁) _)⟩

private theorem cauchy_integral {a : ℝ≥0} (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ t, f t ∂cauchyMeasure 0 a) = ∫ t, f t * cauchyPDFReal 0 a t := by
  rw [cauchyMeasure_of_scale_ne_zero 0 ha.ne',
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 a)
      (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 ha.ne' t).le,
    smul_eq_mul, mul_comm]

private theorem integrable_unit {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (h₀ : ∀ t, 0 ≤ f t)
    (h₁ : ∀ t, f t ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa [Real.norm_of_nonneg (h₀ t)] using h₁ t)

private theorem deficit_mass_le (m : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ (∫ u : ℝ, deficit m r u) ∧ (∫ u : ℝ, deficit m r u) ≤ Real.pi * m := by
  have hint := (poisson_deficit_localization 1 (by norm_num) 0 m).1 r hr |>.1
  have hbound (u : ℝ) : deficit m r u ≤ Real.pi * (m : ℝ) * cauchyPDFReal 0 1 u := by
    have h := (deficit_le_cauchy (h := 1) (by norm_num) 0 u m hr).2
    simp only [sub_zero, NNReal.coe_one, div_one, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hr.2) (cauchyPDF_pos 0 (by norm_num) u).le)
  refine ⟨integral_nonneg fun u => (deficit_unit m hr u).1, ?_⟩
  calc
    _ ≤ ∫ u : ℝ, (Real.pi * (m : ℝ)) * cauchyPDFReal 0 1 u :=
      integral_mono hint ((integrable_cauchyPDFReal 0).const_mul _) hbound
    _ = _ := by rw [integral_const_mul, integral_cauchyPDFReal_eq_one 0 (by norm_num), mul_one]

private theorem finite_integral_error {μ : Measure ℝ} [IsFiniteMeasure μ]
    (d : ℕ → ℝ → ℝ) (hd : ∀ i, Measurable (d i)) (h₀ : ∀ i t, 0 ≤ d i t)
    (h₁ : ∀ i t, d i t ≤ 1) (N : ℕ) :
    0 ≤ (∑ i ∈ Finset.range N, ∫ t, d i t ∂μ) -
        (∫ t, 1 - ∏ i ∈ Finset.range N, (1 - d i t) ∂μ) ∧
    (∑ i ∈ Finset.range N, ∫ t, d i t ∂μ) -
        (∫ t, 1 - ∏ i ∈ Finset.range N, (1 - d i t) ∂μ) ≤
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, ∫ t, d i t * d j t ∂μ := by
  have hint (i : ℕ) := integrable_unit (μ := μ) (hd i) (h₀ i) (h₁ i)
  have hpair (i j : ℕ) : Integrable (fun t => d i t * d j t) μ :=
    integrable_unit ((hd i).mul (hd j)) (fun t => mul_nonneg (h₀ i t) (h₀ j t))
      (fun t => (mul_le_of_le_one_right (h₀ i t) (h₁ j t)).trans (h₁ i t))
  have hlossMeas : Measurable (fun t => 1 - ∏ i ∈ Finset.range N, (1 - d i t)) := by
    fun_prop
  have hloss₀ (t : ℝ) : 0 ≤ 1 - ∏ i ∈ Finset.range N, (1 - d i t) :=
    sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (h₁ i t))
      (fun i _ => sub_le_self 1 (h₀ i t)))
  have hloss₁ (t : ℝ) : 1 - ∏ i ∈ Finset.range N, (1 - d i t) ≤ 1 :=
    sub_le_self _ (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h₁ i t))
  have hloss := integrable_unit (μ := μ) hlossMeas hloss₀ hloss₁
  have hdiff : Integrable (fun t => (∑ i ∈ Finset.range N, d i t) -
      (1 - ∏ i ∈ Finset.range N, (1 - d i t))) μ :=
    (integrable_finsetSum _ fun i _ => hint i).sub hloss
  have hsum : Integrable (fun t => ∑ j ∈ Finset.range N,
      ∑ i ∈ Finset.range j, d i t * d j t) μ :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hpair i j
  have hpoint (t : ℝ) := finite_deficit_error (fun i => d i t) (fun i => h₀ i t)
    (fun i => h₁ i t) N
  have hg₀ : 0 ≤ ∫ t, (∑ i ∈ Finset.range N, d i t) -
      (1 - ∏ i ∈ Finset.range N, (1 - d i t)) ∂μ :=
    integral_nonneg fun t => (hpoint t).1
  have hg₁ := integral_mono hdiff hsum fun t => (hpoint t).2
  rw [integral_sub (integrable_finsetSum _ fun i _ => hint i) hloss,
    integral_finsetSum _ fun i _ => hint i] at hg₀ hg₁
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hpair i j] at hg₁
  simp_rw [integral_finsetSum _ fun i _ => hpair i _] at hg₁
  exact ⟨hg₀, hg₁⟩

private theorem pair_scaled_bound {a : ℝ≥0} (ha : 0 < a) {h : ℝ} (hh : 0 < h)
    {γ η : ℝ} (hne : γ ≠ η) (m n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    h⁻¹ * (∫ t, deficit m r ((t - γ) / h) * deficit n r ((t - η) / h)
      ∂cauchyMeasure 0 a) ≤
      (2 * (m : ℝ) * (n : ℝ) / ((a : ℝ) * (γ - η) ^ 2)) * h ^ 2 := by
  have ha' : 0 < (a : ℝ) := ha
  have hH : 0 < h.toNNReal := by exact Real.toNNReal_pos.mpr hh
  have hcast : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh.le
  have hden : 0 < (a : ℝ) * (γ - η) ^ 2 := mul_pos ha' (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hbig : 0 < (a : ℝ) * ((γ - η) ^ 2 + 4 * h ^ 2) := by positivity
  have hpair := (poisson_deficit_overlap ha hH γ η m n hr hr).2
  simp only [hcast] at hpair
  rw [cauchy_integral ha]
  calc
    _ ≤ h⁻¹ * (2 * (m : ℝ) * (n : ℝ) * r * r * h ^ 3 /
        ((a : ℝ) * ((γ - η) ^ 2 + 4 * h ^ 2))) :=
      mul_le_mul_of_nonneg_left hpair (inv_nonneg.mpr hh.le)
    _ ≤ h⁻¹ * (2 * (m : ℝ) * (n : ℝ) * h ^ 3 / ((a : ℝ) * (γ - η) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
      calc
        _ ≤ (2 * (m : ℝ) * (n : ℝ) * h ^ 3) /
            ((a : ℝ) * ((γ - η) ^ 2 + 4 * h ^ 2)) := by
          apply div_le_div_of_nonneg_right _ hbig.le
          have hr₂ : r * r ≤ 1 := (mul_le_of_le_one_right hr.1 hr.2).trans hr.2
          calc
            _ = (2 * (m : ℝ) * (n : ℝ) * h ^ 3) * (r * r) := by ring
            _ ≤ _ := mul_le_of_le_one_right (by positivity) hr₂
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden
          (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg h]) ha'.le)
    _ = _ := by field_simp [hh.ne', hden.ne']

private theorem finite_scaled_gap {a : ℝ≥0} (ha : 0 < a) {h : ℝ} (hh : 0 < h)
    (γ : ℕ → ℝ) (hγ : Function.Injective γ) (m : ℕ → ℕ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    let d (i : ℕ) (t : ℝ) := deficit (m i) r ((t - γ i) / h)
    let gap := (∑ i ∈ Finset.range N, h⁻¹ * ∫ t, d i t ∂cauchyMeasure 0 a) -
      h⁻¹ * (∫ t, 1 - ∏ i ∈ Finset.range N, (1 - d i t) ∂cauchyMeasure 0 a)
    0 ≤ gap ∧ gap ≤
      (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j,
        2 * (m i : ℝ) * (m j : ℝ) / ((a : ℝ) * (γ i - γ j) ^ 2)) * h ^ 2 := by
  let d (i : ℕ) (t : ℝ) := deficit (m i) r ((t - γ i) / h)
  have hd (i : ℕ) : Measurable (d i) :=
    ((continuous_deficit (m i) r).comp ((continuous_id.sub continuous_const).div_const h)).measurable
  have h₀ (i : ℕ) (t : ℝ) : 0 ≤ d i t := (deficit_unit (m i) hr _).1
  have h₁ (i : ℕ) (t : ℝ) : d i t ≤ 1 := (deficit_unit (m i) hr _).2
  have hg := finite_integral_error (μ := cauchyMeasure 0 a) d hd h₀ h₁ N
  dsimp only
  rw [← Finset.mul_sum, ← mul_sub]
  refine ⟨mul_nonneg (inv_nonneg.mpr hh.le) hg.1, ?_⟩
  refine (mul_le_mul_of_nonneg_left hg.2 (inv_nonneg.mpr hh.le)).trans ?_
  simp only [Finset.mul_sum, Finset.sum_mul, d]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i hi
  exact pair_scaled_bound ha hh (fun eq => Nat.ne_of_lt (Finset.mem_range.mp hi) (hγ eq))
    (m i) (m j) hr

private theorem finite_single_limits {a : ℝ≥0} (ha : 0 < a)
    (γ : ℕ → ℝ) (m : ℕ → ℕ) (N : ℕ) :
    TendstoUniformlyOn
      (fun h r : ℝ => ∑ i ∈ Finset.range N,
        h⁻¹ * ∫ t, deficit (m i) r ((t - γ i) / h) ∂cauchyMeasure 0 a)
      (fun r => ∑ i ∈ Finset.range N, cauchyPDFReal 0 a (γ i) *
        ∫ u : ℝ, deficit (m i) r u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  induction N with
  | zero =>
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun h r hr => by simpa using hε
  | succ N ih =>
      have hsingle := (poisson_deficit_localization a ha (γ N) (m N)).2
      have hsingle' : TendstoUniformlyOn
          (fun h r : ℝ => h⁻¹ * ∫ t, deficit (m N) r ((t - γ N) / h) ∂cauchyMeasure 0 a)
          (fun r => cauchyPDFReal 0 a (γ N) * ∫ u : ℝ, deficit (m N) r u)
          (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
        simpa only [cauchy_integral ha] using hsingle
      have hadd := ih.add hsingle'
      simp only [Finset.sum_range_succ]
      exact hadd

private theorem finite_product_limit {a : ℝ≥0} (ha : 0 < a)
    (γ : ℕ → ℝ) (hγ : Function.Injective γ) (m : ℕ → ℕ) (N : ℕ) :
    TendstoUniformlyOn
      (fun h r : ℝ => h⁻¹ * (∫ t, 1 - ∏ i ∈ Finset.range N,
        (1 - deficit (m i) r ((t - γ i) / h)) ∂cauchyMeasure 0 a))
      (fun r => ∑ i ∈ Finset.range N, cauchyPDFReal 0 a (γ i) *
        ∫ u : ℝ, deficit (m i) r u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  let K : ℝ := ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j,
        2 * (m i : ℝ) * (m j : ℝ) / ((a : ℝ) * (γ i - γ j) ^ 2)
  have hK : Tendsto (fun h : ℝ => K * h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := K)).mul (ht.pow 2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (finite_single_limits ha γ m N))
      (ε / 2) (by positivity),
    (tendsto_order.1 hK).2 (ε / 2) (by positivity),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hsingle hsmall hh
  intro r hr
  let A : ℝ := h⁻¹ * (∫ t, 1 - ∏ i ∈ Finset.range N,
        (1 - deficit (m i) r ((t - γ i) / h)) ∂cauchyMeasure 0 a)
  let B : ℝ := ∑ i ∈ Finset.range N,
      h⁻¹ * ∫ t, deficit (m i) r ((t - γ i) / h) ∂cauchyMeasure 0 a
  let C : ℝ := ∑ i ∈ Finset.range N, cauchyPDFReal 0 a (γ i) *
      ∫ u : ℝ, deficit (m i) r u
  have hg := finite_scaled_gap ha hh γ hγ m hr N
  change 0 ≤ B - A ∧ B - A ≤ K * h ^ 2 at hg
  change dist C A < ε
  calc
    dist C A ≤ dist C B + dist B A := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hsingle r hr) (by
      rw [Real.dist_eq, abs_of_nonneg hg.1]
      exact hg.2.trans_lt hsmall)
    _ = ε := by ring

private theorem normalized_tail_gap {a : ℝ≥0} (ha : 0 < a) {h : ℝ} (hh : 0 < h)
    (hha : h ≤ (a : ℝ)) (γ : ℕ → ℝ) (m : ℕ → ℕ)
    (hs : Summable (fun i => (m i : ℝ) * cauchyPDFReal 0 a (γ i)))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    let factor (i : ℕ) (t : ℝ) := 1 - deficit (m i) r ((t - γ i) / h)
    let A := h⁻¹ * (∫ t, 1 - ∏' i, factor i t ∂cauchyMeasure 0 a)
    let B := h⁻¹ * (∫ t, 1 - ∏ i ∈ Finset.range N, factor i t ∂cauchyMeasure 0 a)
    0 ≤ A - B ∧ A - B ≤
      (2 * Real.pi) * ∑' i : ↑(Finset.range N : Set ℕ)ᶜ,
        (m i : ℝ) * cauchyPDFReal 0 a (γ i) := by
  classical
  let μ := cauchyMeasure 0 a
  let F := Finset.range N
  let factor (i : ℕ) (t : ℝ) := 1 - deficit (m i) r ((t - γ i) / h)
  let gap (t : ℝ) := (∏ i ∈ F, factor i t) - ∏' i, factor i t
  let finiteLoss (t : ℝ) := 1 - ∏ i ∈ F, factor i t
  let fullLoss (t : ℝ) := 1 - ∏' i, factor i t
  have hH : 0 < h.toNNReal := Real.toNNReal_pos.mpr hh
  have hcast : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh.le
  have htail := poisson_deficit_tail ha hH γ m (fun _ => r) (fun _ => hr) hs F
  simp only [hcast] at htail
  change Integrable gap μ ∧ 0 ≤ h⁻¹ * (∫ t, gap t ∂μ) ∧
    h⁻¹ * (∫ t, gap t ∂μ) ≤ Real.pi * (1 + h / (a : ℝ)) *
      ∑' i : ↑(F : Set ℕ)ᶜ, (m i : ℝ) * r * cauchyPDFReal 0 a (γ i) at htail
  have hf (i : ℕ) : Measurable (factor i) := by
    unfold factor deficit
    fun_prop
  have hf₀ (i : ℕ) (t : ℝ) : 0 ≤ factor i t :=
    sub_nonneg.mpr (deficit_unit (m i) hr _).2
  have hf₁ (i : ℕ) (t : ℝ) : factor i t ≤ 1 :=
    sub_le_self _ (deficit_unit (m i) hr _).1
  have hfinite : Integrable finiteLoss μ := by
    apply integrable_unit
    · dsimp only [finiteLoss]
      fun_prop
    · intro t
      exact sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ => hf₀ i t) (fun i _ => hf₁ i t))
    · intro t
      exact sub_le_self _ (Finset.prod_nonneg fun i _ => hf₀ i t)
  have heq : fullLoss = fun t => finiteLoss t + gap t := by
    funext t
    dsimp only [fullLoss, finiteLoss, gap]
    ring
  have hvalue : (∫ t, fullLoss t ∂μ) =
      (∫ t, finiteLoss t ∂μ) + ∫ t, gap t ∂μ := by
    rw [heq, integral_add hfinite htail.1]
  have hmass₀ (i : ℕ) : 0 ≤ (m i : ℝ) * cauchyPDFReal 0 a (γ i) :=
    mul_nonneg (Nat.cast_nonneg _) (cauchyPDF_pos 0 ha.ne' _).le
  have hsum₀ : 0 ≤ ∑' i : ↑(F : Set ℕ)ᶜ, (m i : ℝ) * cauchyPDFReal 0 a (γ i) :=
    tsum_nonneg fun i => hmass₀ i
  have hdom : (∑' i : ↑(F : Set ℕ)ᶜ, (m i : ℝ) * r * cauchyPDFReal 0 a (γ i)) ≤
      ∑' i : ↑(F : Set ℕ)ᶜ, (m i : ℝ) * cauchyPDFReal 0 a (γ i) := by
    calc
      _ = ∑' i : ↑(F : Set ℕ)ᶜ, r * ((m i : ℝ) * cauchyPDFReal 0 a (γ i)) := by
        congr 1
        funext i
        ring
      _ = _ * _ := tsum_mul_left
      _ ≤ _ := mul_le_of_le_one_left hsum₀ hr.2
  have ha' : 0 < (a : ℝ) := ha
  have hratio : h / (a : ℝ) ≤ 1 := (div_le_one ha').mpr hha
  have hmult : 0 ≤ Real.pi * (1 + h / (a : ℝ)) := by positivity
  have hmult' : Real.pi * (1 + h / (a : ℝ)) ≤ 2 * Real.pi := by
    nlinarith only [Real.pi_pos.le, mul_le_mul_of_nonneg_left hratio Real.pi_pos.le]
  dsimp only
  change 0 ≤ h⁻¹ * (∫ t, fullLoss t ∂μ) - h⁻¹ * (∫ t, finiteLoss t ∂μ) ∧ _
  rw [hvalue, mul_add, add_sub_cancel_left]
  refine ⟨htail.2.1, htail.2.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hdom hmult).trans
    (mul_le_mul_of_nonneg_right hmult' hsum₀)

/-- The product deficit localizes to the sum of its single-center masses,
uniformly over the common depth. Pairwise distinct centers need no uniform separation. -/
theorem poisson_deficit_first_order {a : ℝ≥0} (ha : 0 < a)
    (γ : ℕ → ℝ) (hγ : Function.Injective γ) (m : ℕ → ℕ)
    (hs : Summable (fun i => (m i : ℝ) * cauchyPDFReal 0 a (γ i))) :
    TendstoUniformlyOn
      (fun h r : ℝ => h⁻¹ * (∫ t, 1 - ∏' i,
        (1 - deficit (m i) r ((t - γ i) / h)) ∂cauchyMeasure 0 a))
      (fun r => ∑' i, cauchyPDFReal 0 a (γ i) * ∫ u : ℝ, deficit (m i) r u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  let weight (i : ℕ) := (m i : ℝ) * cauchyPDFReal 0 a (γ i)
  let mass (i : ℕ) (r : ℝ) := cauchyPDFReal 0 a (γ i) * ∫ u : ℝ, deficit (m i) r u
  have hmass (i : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖mass i r‖ ≤ Real.pi * weight i := by
    have hb := deficit_mass_le (m i) hr
    have hp := (cauchyPDF_pos 0 ha.ne' (γ i)).le
    rw [Real.norm_of_nonneg (mul_nonneg hp hb.1)]
    dsimp only [mass, weight]
    calc
      _ ≤ cauchyPDFReal 0 a (γ i) * (Real.pi * (m i : ℝ)) :=
        mul_le_mul_of_nonneg_left hb.2 hp
      _ = _ := by ring
  have hsumLimit := tendstoUniformlyOn_tsum_nat (hs.mul_left Real.pi) hmass
  have htailLimit : Tendsto
      (fun N : ℕ => ∑' i : ↑(Finset.range N : Set ℕ)ᶜ, weight i) atTop (𝓝 0) :=
    (tendsto_tsum_compl_atTop_zero weight).comp tendsto_finset_range
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hchoose := ((Metric.tendstoUniformlyOn_iff.mp hsumLimit)
    (ε / 3) (by positivity)).and
    ((tendsto_order.1 htailLimit).2 (ε / (6 * Real.pi)) (by positivity))
  obtain ⟨N, hN, htail⟩ := hchoose.exists
  have ha' : 0 < (a : ℝ) := ha
  have hsmallScale : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ≤ (a : ℝ) :=
    (show ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < (a : ℝ) from
      nhdsWithin_le_nhds (eventually_lt_nhds ha')).mono fun _ ht => ht.le
  filter_upwards [
    (Metric.tendstoUniformlyOn_iff.mp (finite_product_limit ha γ hγ m N))
      (ε / 3) (by positivity), hsmallScale,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hfinite hha hh
  intro r hr
  let A : ℝ := h⁻¹ * (∫ t, 1 - ∏' i,
        (1 - deficit (m i) r ((t - γ i) / h)) ∂cauchyMeasure 0 a)
  let B : ℝ := h⁻¹ * (∫ t, 1 - ∏ i ∈ Finset.range N,
        (1 - deficit (m i) r ((t - γ i) / h)) ∂cauchyMeasure 0 a)
  let C : ℝ := ∑ i ∈ Finset.range N, mass i r
  let L : ℝ := ∑' i, mass i r
  have hg := normalized_tail_gap ha hh hha γ m hs hr N
  change 0 ≤ A - B ∧ A - B ≤
    (2 * Real.pi) * ∑' i : ↑(Finset.range N : Set ℕ)ᶜ, weight i at hg
  have hgap : dist B A < ε / 3 := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg hg.1]
    apply hg.2.trans_lt
    have hπ : 0 < 6 * Real.pi := by positivity
    have ht := (lt_div_iff₀ hπ).mp htail
    linarith only [ht]
  change dist L A < ε
  calc
    _ ≤ dist L C + dist C A := dist_triangle _ _ _
    _ ≤ dist L C + (dist C B + dist B A) := add_le_add_right (dist_triangle C B A) (dist L C)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add (hN r hr) (add_lt_add (hfinite r hr) hgap)
    _ = ε := by ring

end D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder
