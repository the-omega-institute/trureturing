import D5.S3.Weil.Mertens.IntegratedExplicit.CompleteMangoldtLaplace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The signed exponential smoothing identity for the complete Mangoldt ramp.
Each finite cutoff is integrated term by term, with the affine branch of
each hinge integrated from its own breakpoint. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace D5.S3.Weil.Mertens.IntegratedExplicit.MangoldtExponentialKernelDraft

open D5.S3.Arith.Robin.CompleteMertensPeak (U)

private def kernel (v : ℝ) : ℝ := (v - 2) * Real.exp (-v)

private theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  fun_prop

private def exponentialTerm (x : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / x)

private theorem pow_exp_integrable (k : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ k * Real.exp (-v)) (Ioi 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_one_mul, one_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (k : ℝ)) (p := 1) (b := 1)
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg k)) zero_lt_one zero_lt_one)

private theorem pow_exp_tendsto (k : ℕ) :
    Tendsto (fun v : ℝ => v ^ k * Real.exp (-v)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast, neg_one_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 1 zero_lt_one

private theorem pow_exp_integral (k : ℕ) :
    (∫ v : ℝ in Ioi 0, v ^ k * Real.exp (-v)) = (k.factorial : ℝ) := by
  calc
    _ = ∫ v : ℝ in Ioi 0, Real.exp (-v) * v ^ ((k : ℝ) + 1 - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      change v ^ k * Real.exp (-v) = Real.exp (-v) * v ^ ((k : ℝ) + 1 - 1)
      rw [show (k : ℝ) + 1 - 1 = k by ring, Real.rpow_natCast, mul_comm]
    _ = Real.Gamma ((k : ℝ) + 1) := (Real.Gamma_eq_integral (by positivity)).symm
    _ = _ := Real.Gamma_nat_eq_factorial k

private theorem vonMangoldt_le_nat (n : ℕ) :
    ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) :=
  ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))

private theorem exponentialTerm_summable {x : ℝ} (hx : 0 < x) :
    Summable (exponentialTerm x) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 1 (inv_pos.mpr hx)
  have hmajor : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ) / x)) := by
    convert h using 1
    funext n
    rw [pow_one, show -(n : ℝ) / x = -x⁻¹ * n by rw [div_eq_mul_inv]; ring]
  exact hmajor.of_nonneg_of_le
    (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (vonMangoldt_le_nat n) (Real.exp_nonneg _))

private theorem ramp_le_arg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    mangoldtRamp n t ≤ t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [mangoldtRamp] using ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases hnt : (n : ℝ) ≤ t
  · rw [ramp_eq_affine (Nat.pos_of_ne_zero hn) hnt]
    have hdiv := (one_le_div hn').mpr hnt
    calc
      _ ≤ (n : ℝ) * (t / (n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (vonMangoldt_le_nat n) (sub_nonneg.mpr hdiv)
      _ = t - (n : ℝ) := by field_simp [hn'.ne']
      _ ≤ t := sub_le_self _ hn'.le
  · rw [ramp_zero_of_lt ht (lt_of_not_ge hnt)]
    exact ht

private theorem part_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    mangoldtPart t ≤ 2 * t ^ 2 + 1 := by
  have hfloor := Nat.floor_le ht
  have hcut : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := Nat.lt_of_floor_lt (Nat.lt_succ_self _)
  rw [mangoldtPart_eq_range ht hcut]
  calc
    _ ≤ ∑ _n ∈ Finset.range (⌊t⌋₊ + 1), t :=
      Finset.sum_le_sum fun n _ => ramp_le_arg ht n
    _ = ((⌊t⌋₊ : ℕ) : ℝ) * t + t := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ t * t + t := add_le_add_left (mul_le_mul_of_nonneg_right hfloor ht) _
    _ ≤ 2 * t ^ 2 + 1 := by nlinarith [sq_nonneg (t - (1 / 2 : ℝ))]

private def majorant (C v : ℝ) : ℝ :=
  (v + 2) * (C * v ^ 2 + 1) * Real.exp (-v)

private theorem majorant_integrable (C : ℝ) : IntegrableOn (majorant C) (Ioi 0) := by
  have h :=
    (((pow_exp_integrable 3).const_mul C).add
      ((pow_exp_integrable 2).const_mul (2 * C))).add
      ((pow_exp_integrable 1).add ((pow_exp_integrable 0).const_mul 2))
  apply h.congr
  filter_upwards with v
  change C * (v ^ 3 * Real.exp (-v)) + 2 * C * (v ^ 2 * Real.exp (-v)) +
    (v ^ 1 * Real.exp (-v) + 2 * (v ^ 0 * Real.exp (-v))) = majorant C v
  simp only [majorant, pow_one, pow_zero, one_mul]
  ring

private theorem norm_kernel_mul_le {C v y : ℝ} (hv : 0 ≤ v)
    (hy : |y| ≤ C * v ^ 2 + 1) :
    ‖kernel v * y‖ ≤ majorant C v := by
  have hk : |v - 2| ≤ v + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, kernel, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ = (|v - 2| * |y|) * Real.exp (-v) := by ring
    _ ≤ majorant C v := mul_le_mul_of_nonneg_right
      (mul_le_mul hk hy (abs_nonneg _) (by positivity)) (Real.exp_nonneg _)

private theorem hinge_integrable {x : ℝ} (hx : 0 < x) (n : ℕ) :
    IntegrableOn (fun v : ℝ => kernel v * mangoldtRamp n (x * v)) (Ioi 0) := by
  have hc : Continuous (fun v : ℝ => kernel v * mangoldtRamp n (x * v)) :=
    kernel_continuous.mul ((mangoldtRamp_continuous n).comp (by fun_prop))
  apply (majorant_integrable (x ^ 2)).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := hv
  have h := ramp_le_arg (mul_nonneg hx.le hv'.le) n
  apply norm_kernel_mul_le hv'.le
  rw [abs_of_nonneg (mangoldtRamp_nonneg n (x * v))]
  exact h.trans (by nlinarith [sq_nonneg (x * v - (1 / 2 : ℝ))])

/-- Integration of the affine branch, starting at its zero. -/
private theorem affine_kernel_integral (a : ℝ) (ha : 0 ≤ a) :
    (∫ v : ℝ in Ioi a, kernel v * (v - a)) = a * Real.exp (-a) := by
  let primitive : ℝ → ℝ := fun v => -((v ^ 2 - a * v + a) * Real.exp (-v))
  have hd (v : ℝ) : HasDerivAt primitive (kernel v * (v - a)) v := by
    have hp := (((hasDerivAt_id v).pow 2).sub ((hasDerivAt_id v).const_mul a)).add_const a
    have he := (hasDerivAt_id v).neg.exp
    convert (hp.mul he).neg using 1
    · funext w
      simp [primitive]
    · simp [kernel]
      ring
  have hi : IntegrableOn (fun v : ℝ => kernel v * (v - a)) (Ioi a) := by
    have hp :=
      ((pow_exp_integrable 2).sub ((pow_exp_integrable 1).const_mul (a + 2))).add
        ((pow_exp_integrable 0).const_mul (2 * a))
    refine (hp.mono_set (Ioi_subset_Ioi ha)).congr_fun (fun v _ => ?_) measurableSet_Ioi
    change v ^ 2 * Real.exp (-v) - (a + 2) * (v ^ 1 * Real.exp (-v)) +
      2 * a * (v ^ 0 * Real.exp (-v)) = kernel v * (v - a)
    simp only [kernel, pow_one, pow_zero, one_mul]
    ring
  have ht : Tendsto primitive atTop (𝓝 0) := by
    have hp := (((pow_exp_tendsto 2).sub ((pow_exp_tendsto 1).const_mul a)).add
      ((pow_exp_tendsto 0).const_mul a)).neg
    simp only [mul_zero, sub_zero, add_zero, neg_zero] at hp
    refine hp.congr (fun v => ?_)
    simp only [primitive, pow_one, pow_zero]
    ring
  calc
    _ = 0 - primitive a := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => hd v) hi ht
    _ = _ := by dsimp [primitive]; ring

private theorem hinge_integral {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (∫ v : ℝ in Ioi 0, kernel v * mangoldtRamp n (x * v)) = exponentialTerm x n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mangoldtRamp, exponentialTerm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let a : ℝ := (n : ℝ) / x
  let c : ℝ := ArithmeticFunction.vonMangoldt n * (x / (n : ℝ))
  have ha : 0 < a := div_pos hn' hx
  have hxa : x * a = (n : ℝ) := by
    dsimp [a]
    field_simp [hx.ne'] <;> ring
  have he :
      (Ioi (0 : ℝ)).indicator (fun v => kernel v * mangoldtRamp n (x * v)) =
        (Ioi a).indicator (fun v => c * (kernel v * (v - a))) := by
    funext v
    by_cases hv : a < v
    · have hv' : (0 : ℝ) < v := ha.trans hv
      have hnv : (n : ℝ) ≤ x * v := by
        rw [← hxa]
        exact mul_le_mul_of_nonneg_left hv.le hx.le
      rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv'),
        indicator_of_mem (show v ∈ Ioi a from hv),
        ramp_eq_affine (Nat.pos_of_ne_zero hn) hnv]
      have hfactor : x * v / (n : ℝ) - 1 = x / (n : ℝ) * (v - a) := by
        dsimp [a]
        field_simp [hx.ne', hn'.ne'] <;> ring
      rw [hfactor]
      dsimp [c]
      ring
    · have hnv : x * v ≤ (n : ℝ) := by
        rw [← hxa]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt hv) hx.le
      have hz : mangoldtRamp n (x * v) = 0 := by
        unfold mangoldtRamp
        rw [max_eq_right (sub_nonpos.mpr ((div_le_one hn').mpr hnv)), mul_zero]
      rw [indicator_of_notMem (show v ∉ Ioi a from hv)]
      by_cases hv₀ : v ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hv₀, hz, mul_zero]
      · rw [indicator_of_notMem hv₀]
  rw [← integral_indicator measurableSet_Ioi, he, integral_indicator measurableSet_Ioi,
    integral_const_mul, affine_kernel_integral a ha.le]
  have hca : c * a = ArithmeticFunction.vonMangoldt n := by
    dsimp [a, c]
    field_simp [hx.ne', hn'.ne'] <;> ring
  rw [← mul_assoc, hca]
  simp only [exponentialTerm, a, neg_div]

/-- The finite ramp cutoffs converge under a common integrable polynomial bound. -/
private theorem part_kernel_integral {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => kernel v * mangoldtPart (x * v)) (Ioi 0) ∧
      (∫ v : ℝ in Ioi 0, kernel v * mangoldtPart (x * v)) = ∑' n, exponentialTerm x n := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f : ℕ → ℝ → ℝ := fun N v =>
    kernel v * ∑ n ∈ Finset.range N, mangoldtRamp n (x * v)
  let g : ℝ → ℝ := fun v => kernel v * mangoldtPart (x * v)
  let bound : ℝ → ℝ := majorant (2 * x ^ 2)
  have hbound : Integrable bound μ := majorant_integrable _
  have hg : Measurable g := by
    have hm : Measurable (fun v : ℝ => mangoldtPart (x * v)) := by
      change Measurable (fun v : ℝ => ∑' n : ℕ, mangoldtRamp n (x * v))
      exact Measurable.tsum fun n =>
        ((mangoldtRamp_continuous n).comp (by fun_prop)).measurable
    exact kernel_continuous.measurable.mul hm
  have hpart_bound {v : ℝ} (hv : 0 < v) :
      mangoldtPart (x * v) ≤ 2 * x ^ 2 * v ^ 2 + 1 := by
    simpa only [mul_pow, mul_assoc] using part_le_quadratic (mul_nonneg hx.le hv.le)
  have hgi : Integrable g μ := by
    apply hbound.mono' hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    apply norm_kernel_mul_le hv'.le
    have hnonneg : 0 ≤ mangoldtPart (x * v) :=
      tsum_nonneg (fun n => mangoldtRamp_nonneg n (x * v))
    rw [abs_of_nonneg hnonneg]
    exact hpart_bound hv'
  refine ⟨hgi, ?_⟩
  have hf (N : ℕ) : AEStronglyMeasurable (f N) μ := by
    have hs : Continuous (fun v : ℝ => ∑ n ∈ Finset.range N, mangoldtRamp n (x * v)) :=
      continuous_finsetSum _ fun n _ => (mangoldtRamp_continuous n).comp (by fun_prop)
    exact (kernel_continuous.mul hs).aestronglyMeasurable
  have hf_bound (N : ℕ) : ∀ᵐ v ∂μ, ‖f N v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    apply norm_kernel_mul_le hv'.le
    rw [abs_of_nonneg (Finset.sum_nonneg (fun n _ => mangoldtRamp_nonneg n (x * v)))]
    exact ((mangoldtPart_summable (mul_nonneg hx.le hv'.le)).sum_le_tsum (Finset.range N)
      (fun n _ => mangoldtRamp_nonneg n (x * v))).trans (hpart_bound hv')
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun N => f N v) atTop (𝓝 (g v)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (x * v)] with N hN
    change kernel v * mangoldtPart (x * v) =
      kernel v * ∑ n ∈ Finset.range N, mangoldtRamp n (x * v)
    rw [mangoldtPart_eq_range (mul_nonneg hx.le hv'.le) hN]
  have hIntegral :
      Tendsto (fun N => ∫ v, f N v ∂μ) atTop (𝓝 (∫ v, g v ∂μ)) :=
    tendsto_integral_of_dominated_convergence bound hf hbound hf_bound hlim
  have hfinite (N : ℕ) : (∫ v, f N v ∂μ) = ∑ n ∈ Finset.range N, exponentialTerm x n := by
    calc
      _ = ∫ v : ℝ in Ioi 0, ∑ n ∈ Finset.range N, kernel v * mangoldtRamp n (x * v) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v _
        simp only [f, Finset.mul_sum]
      _ = _ := by
        rw [integral_finsetSum _ (fun n _ => hinge_integrable hx n)]
        exact Finset.sum_congr rfl (fun n _ => hinge_integral hx n)
  have hSeries := (exponentialTerm_summable hx).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hIntegral (hSeries.congr fun N => (hfinite N).symm)

private theorem abs_mul_log_le {t : ℝ} (ht : 0 ≤ t) :
    |t * Real.log t| ≤ t ^ 2 + 1 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [Real.self_sub_one_le_mul_log ht, sq_nonneg t]
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_self ht) ht
    nlinarith only [h]

private theorem linear_kernel_integral :
    IntegrableOn (fun v : ℝ => kernel v * v) (Ioi 0) ∧
      (∫ v : ℝ in Ioi 0, kernel v * v) = 0 := by
  have hEq : EqOn (fun v : ℝ => kernel v * v)
      (fun v => v ^ 2 * Real.exp (-v) - 2 * (v ^ (1 : ℕ) * Real.exp (-v))) (Ioi 0) := by
    intro v _
    simp only [kernel, pow_one]
    ring
  have h1 := (pow_exp_integrable 1).const_mul (2 : ℝ)
  have h2 := pow_exp_integrable 2
  refine ⟨(h2.sub h1).congr_fun hEq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_sub h2 h1, integral_const_mul,
    pow_exp_integral, pow_exp_integral]
  norm_num [Nat.factorial]

private theorem log_kernel_integral {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => kernel v * (x * v * Real.log (x * v))) (Ioi 0) ∧
      (∫ v : ℝ in Ioi 0, kernel v * (x * v * Real.log (x * v))) = x := by
  let g : ℝ → ℝ := fun v => x * v * Real.log (x * v)
  let primitive : ℝ → ℝ := fun v => -(v * Real.exp (-v)) * g v
  have hg : Continuous g := Real.continuous_mul_log.comp (by fun_prop)
  have hgi : IntegrableOn (fun v : ℝ => kernel v * g v) (Ioi 0) := by
    apply (majorant_integrable (x ^ 2)).mono' (kernel_continuous.mul hg).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    apply norm_kernel_mul_le hv'.le
    simpa only [g, mul_pow] using abs_mul_log_le (mul_nonneg hx.le hv'.le)
  refine ⟨hgi, ?_⟩
  have hc : Continuous primitive :=
    (show Continuous (fun v : ℝ => -(v * Real.exp (-v))) by fun_prop).mul hg
  have hd (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      HasDerivAt primitive
        (kernel v * g v - x * (v ^ (1 : ℕ) * Real.exp (-v))) v := by
    have hlog := (Real.hasDerivAt_mul_log (mul_pos hx (show 0 < v from hv)).ne').comp v
      ((hasDerivAt_id v).const_mul x)
    have hexp := (hasDerivAt_id v).neg.exp
    have hp := ((hasDerivAt_id v).mul hexp).neg
    convert hp.mul hlog using 1
    · funext w
      simp [primitive, g]
    · simp [kernel, g]
      ring
  have ht : Tendsto primitive atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h : Tendsto (fun v : ℝ => x ^ 2 * (v ^ 3 * Real.exp (-v)) + v * Real.exp (-v))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero, pow_one] using
        (((pow_exp_tendsto 3).const_mul (x ^ 2)).add (pow_exp_tendsto 1))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    change ‖-(v * Real.exp (-v)) * g v‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg hv (Real.exp_nonneg _))]
    calc
      _ ≤ (v * Real.exp (-v)) * ((x * v) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (abs_mul_log_le (mul_nonneg hx.le hv))
          (mul_nonneg hv (Real.exp_nonneg _))
      _ = _ := by ring
  have hi := (pow_exp_integrable 1).const_mul x
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd (hgi.sub hi) ht
  rw [integral_sub hgi hi, integral_const_mul, pow_exp_integral] at h
  norm_num [primitive, Nat.factorial] at h
  linarith only [h]

/-- Exact exponential smoothing for the actual complete Mangoldt error.
The series starts at zero, whose von Mangoldt coefficient vanishes. -/
theorem signed_kernel_transfer {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / x)) - x =
      ∫ v : ℝ in Ioi 0, (v - 2) * Real.exp (-v) * U (x * v) := by
  obtain ⟨hpart, hpart_eq⟩ := part_kernel_integral hx
  obtain ⟨hlog, hlog_eq⟩ := log_kernel_integral hx
  obtain ⟨hlinear, hlinear_eq⟩ := linear_kernel_integral
  let c : ℝ := (1 + Real.eulerMascheroniConstant) * x
  have hlin := hlinear.const_mul c
  change (∑' n, exponentialTerm x n) - x = ∫ v : ℝ in Ioi 0, kernel v * U (x * v)
  symm
  calc
    _ = ∫ v : ℝ in Ioi 0,
        kernel v * mangoldtPart (x * v) - kernel v * (x * v * Real.log (x * v)) +
          c * (kernel v * v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      change kernel v * U (x * v) =
        kernel v * mangoldtPart (x * v) - kernel v * (x * v * Real.log (x * v)) +
          c * (kernel v * v)
      rw [U_eq_complete_ramps (mul_nonneg hx.le (show 0 < v from hv).le)]
      dsimp [c]
      ring
    _ = _ := by
      change (∫ v in Ioi 0,
        ((fun w => kernel w * mangoldtPart (x * w)) -
          (fun w => kernel w * (x * w * Real.log (x * w)))) v + c * (kernel v * v)) =
          (∑' n, exponentialTerm x n) - x
      rw [integral_add (hpart.sub hlog) hlin, integral_sub' hpart hlog, integral_const_mul,
        hpart_eq, hlog_eq, hlinear_eq, mul_zero, add_zero]

end D5.S3.Weil.Mertens.IntegratedExplicit.MangoldtExponentialKernelDraft
