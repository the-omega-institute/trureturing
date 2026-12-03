/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Gamma.Beta]
   utility: none
   digest: Determine the large-order asymptotic of the odd Nyman grid threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The square-root branch of the Nyman kernel has an integral with positive density.
A change of variables to the unit interval gives Beta bounds uniform in the depth. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic

open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (term)

private def kernel (n : ℕ) (b u : ℝ) : ℝ :=
  u ^ 2 / (1 + u ^ 2) ^ 2 * ((1 + u ^ 2 - b)⁻¹) ^ (n + 1)

private theorem kernel_bound (n : ℕ) {b c : ℝ} (hbc : b ≤ c) (hc : c < 1) (u : ℝ) :
    ‖kernel n b u‖ ≤ ((1 - c)⁻¹) ^ (n + 1) * (1 + u ^ 2)⁻¹ := by
  have hd : 0 < 1 - c := sub_pos.mpr hc
  have hbase : 0 < 1 + u ^ 2 := by positivity
  have hgap : 1 - c ≤ 1 + u ^ 2 - b := by linarith [sq_nonneg u]
  have hp : 0 < 1 + u ^ 2 - b := hd.trans_le hgap
  have hfrac : u ^ 2 / (1 + u ^ 2) ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
    rw [div_le_iff₀ (pow_pos hbase 2),
      show (1 + u ^ 2) ^ 2 = (1 + u ^ 2) * (1 + u ^ 2) by ring,
      ← mul_assoc, inv_mul_cancel₀ hbase.ne', one_mul]
    linarith
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ hd hgap) (n + 1)
  rw [kernel, Real.norm_of_nonneg (by positivity), mul_comm (((1 - c)⁻¹) ^ (n + 1))]
  exact mul_le_mul hfrac hpow (by positivity) (inv_nonneg.mpr hbase.le)

private theorem measurable_kernel (n : ℕ) (b : ℝ) : Measurable (kernel n b) := by
  unfold kernel
  fun_prop

private theorem integrable_kernel (n : ℕ) {b : ℝ} (hb : b < 1) :
    Integrable (kernel n b) (volume.restrict (Ioi 0)) := by
  refine ((integrable_inv_one_add_sq.const_mul (((1 - b)⁻¹) ^ (n + 1))).integrableOn).mono'
    (measurable_kernel n b).aestronglyMeasurable ?_
  exact Eventually.of_forall (kernel_bound n le_rfl hb)

private theorem hasDerivAt_kernel (n : ℕ) {b : ℝ} (hb : b < 1) (u : ℝ) :
    HasDerivAt (fun x => kernel n x u) ((n + 1 : ℝ) * kernel (n + 1) b u) b := by
  have hp : 0 < 1 + u ^ 2 - b := by linarith [sq_nonneg u]
  have hs : HasDerivAt (fun x : ℝ => 1 + u ^ 2 - x) (-1) b := by
    simpa [Pi.sub_def, id] using (hasDerivAt_const b (1 + u ^ 2)).sub (hasDerivAt_id b)
  have hinv : HasDerivAt (fun x : ℝ => (1 + u ^ 2 - x)⁻¹)
      ((1 + u ^ 2 - b)⁻¹ ^ 2) b := by
    simpa [Pi.inv_def, one_div, inv_pow] using hs.inv hp.ne'
  convert (hinv.fun_pow (n + 1)).const_mul (u ^ 2 / (1 + u ^ 2) ^ 2) using 1
  · rfl
  · change (n + 1 : ℝ) * (u ^ 2 / (1 + u ^ 2) ^ 2 *
        (1 + u ^ 2 - b)⁻¹ ^ (n + 2)) = _
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [pow_add ((1 + u ^ 2 - b)⁻¹) n 2]
    ring

private theorem hasDerivAt_kernel_integral (n : ℕ) {b : ℝ} (hb : b < 1) :
    HasDerivAt (fun x => ∫ u in Ioi (0 : ℝ), kernel n x u)
      ((n + 1 : ℝ) * ∫ u in Ioi (0 : ℝ), kernel (n + 1) b u) b := by
  let c := (1 + b) / 2
  have hbc : b < c := by dsimp [c]; linarith
  have hc : c < 1 := by dsimp [c]; linarith
  let bound (u : ℝ) := ((n + 1 : ℝ) * ((1 - c)⁻¹) ^ (n + 2)) * (1 + u ^ 2)⁻¹
  have hbint : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Iio_mem_nhds hbc) (Eventually.of_forall (fun x =>
      (measurable_kernel n x).aestronglyMeasurable)) (integrable_kernel n hb)
    (F' := fun x u => (n + 1 : ℝ) * kernel (n + 1) x u)
    ((measurable_kernel (n + 1) b).const_mul (n + 1 : ℝ)).aestronglyMeasurable
    (bound := bound) ?_ hbint ?_).2
  · exact Eventually.of_forall fun u x hx => by
      have h := kernel_bound (n + 1) (mem_Iio.mp hx).le hc u
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ))]
      simpa only [bound, mul_assoc] using
        mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n + 1 : ℝ))
  · exact Eventually.of_forall fun u x hx => hasDerivAt_kernel n ((mem_Iio.mp hx).trans hc) u

private theorem integral_inv_sq :
    (∫ u in Ioi (0 : ℝ), ((1 + u ^ 2)⁻¹) ^ 2) = Real.pi / 4 := by
  let primitive (u : ℝ) := (Real.arctan u + u / (1 + u ^ 2)) / 2
  have hderiv (u : ℝ) : HasDerivAt primitive (((1 + u ^ 2)⁻¹) ^ 2) u := by
    have hs : 0 < 1 + u ^ 2 := by positivity
    have hpoly : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
      convert (hasDerivAt_id u |>.fun_pow 2).const_add 1 using 1 <;> norm_num [id]
    have h := ((Real.hasDerivAt_arctan' u).add
      ((hasDerivAt_id u).div hpoly hs.ne')).div_const 2
    convert h using 1
    · rfl
    · simp only [id]
      field_simp
      ring
  have hfrac : Tendsto (fun u : ℝ => u / (1 + u ^ 2)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_nonneg hu.le (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hsq : u ^ 2 ≤ 1 + u ^ 2 := by linarith
      rw [div_le_iff₀ (by positivity : 0 < 1 + u ^ 2)]
      exact (le_inv_mul_iff₀ hu).2 (by rw [← pow_two]; exact hsq)
  have hlim : Tendsto primitive atTop (𝓝 (Real.pi / 4)) := by
    have h := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).add hfrac).div_const 2
    rw [show Real.pi / 4 = (Real.pi / 2 + 0) / 2 by ring]
    exact h
  simpa [primitive] using
    integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun u _ => hderiv u)
      (fun _ _ => sq_nonneg _) hlim

private theorem inverse_shift (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => (s ^ 2 + u ^ 2)⁻¹) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), (s ^ 2 + u ^ 2)⁻¹) = Real.pi / (2 * s) := by
  have heq : (fun u : ℝ => (s ^ 2 + u ^ 2)⁻¹) =
      fun u : ℝ => (s ^ 2)⁻¹ * (1 + (s⁻¹ * u) ^ 2)⁻¹ := by
    funext u
    have hp : 0 < s ^ 2 + u ^ 2 := by positivity
    have hq : 0 < 1 + (s⁻¹ * u) ^ 2 := by positivity
    field_simp [hs.ne', hp.ne', hq.ne']
  rw [heq]
  refine ⟨((integrable_inv_one_add_mul_sq (inv_ne_zero hs.ne')).const_mul _).integrableOn, ?_⟩
  rw [integral_const_mul]
  have h := integral_comp_mul_left_Ioi (E := ℝ) (fun u : ℝ => (1 + u ^ 2)⁻¹)
    0 (inv_pos.mpr hs)
  simp only [inv_inv, mul_zero, smul_eq_mul] at h
  rw [h, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  field_simp

private theorem kernel_zero_integral {b : ℝ} (hb : b ∈ Ioo 0 1) :
    (∫ u in Ioi (0 : ℝ), kernel 0 b u) =
      Real.pi / 4 * ((1 + Real.sqrt (1 - b))⁻¹) ^ 2 := by
  let s := Real.sqrt (1 - b)
  have hs : 0 < s := Real.sqrt_pos_of_pos (sub_pos.mpr hb.2)
  have hsq : s ^ 2 = 1 - b := Real.sq_sqrt (sub_nonneg.mpr hb.2.le)
  let f (u : ℝ) := (1 + u ^ 2)⁻¹
  let g (u : ℝ) := (s ^ 2 + u ^ 2)⁻¹
  have hf : IntegrableOn f (Ioi 0) := integrable_inv_one_add_sq.integrableOn
  have hg : IntegrableOn g (Ioi 0) := (inverse_shift s hs).1
  have hff : IntegrableOn (fun u => f u ^ 2) (Ioi 0) := by
    refine hf.mono' (by unfold f; fun_prop) (Eventually.of_forall fun u => ?_)
    have hpos : 0 < 1 + u ^ 2 := by positivity
    have hu : f u ≤ 1 := by
      dsimp [f]
      rw [inv_le_one₀ hpos]
      linarith [sq_nonneg u]
    have hnonneg : 0 ≤ f u := by unfold f; positivity
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hnonneg
  have hrewrite : kernel 0 b = fun u =>
      (s ^ 2 / b ^ 2) * (f u - g u) + b⁻¹ * f u ^ 2 := by
    funext u
    have hbase : 0 < 1 + u ^ 2 := by positivity
    have hshift : 0 < s ^ 2 + u ^ 2 := by positivity
    have heq : 1 + u ^ 2 - b = s ^ 2 + u ^ 2 := by linarith [hsq]
    simp only [kernel, zero_add, pow_one, heq, f, g]
    have hb' : b = 1 - s ^ 2 := by linarith
    have hn : 1 - s ^ 2 ≠ 0 := hb' ▸ hb.1.ne'
    rw [hb']
    field_simp [hbase.ne', hshift.ne', hn]
    ring
  rw [hrewrite]
  have hfg : IntegrableOn (fun u => f u - g u) (Ioi 0) := hf.sub hg
  rw [integral_add (hfg.const_mul (s ^ 2 / b ^ 2)) (hff.const_mul b⁻¹),
    integral_const_mul, integral_const_mul, integral_sub hf hg]
  change (s ^ 2 / b ^ 2) *
      ((∫ u in Ioi (0 : ℝ), (1 + u ^ 2)⁻¹) -
        ∫ u in Ioi (0 : ℝ), (s ^ 2 + u ^ 2)⁻¹) +
      b⁻¹ * (∫ u in Ioi (0 : ℝ), ((1 + u ^ 2)⁻¹) ^ 2) = _
  rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, (inverse_shift s hs).2,
    integral_inv_sq]
  change (s ^ 2 / b ^ 2) * (Real.pi / 2 - Real.pi / (2 * s)) +
    b⁻¹ * (Real.pi / 4) = Real.pi / 4 * (1 + s)⁻¹ ^ 2
  have hsb : b = 1 - s ^ 2 := by linarith
  have hb' : 1 - s ^ 2 ≠ 0 := hsb ▸ hb.1.ne'
  have hs1 : (1 + s) ≠ 0 := by positivity
  rw [hsb]
  field_simp [hs.ne', hb', hs1]
  ring

private def rescale (b x : ℝ) : ℝ :=
  Real.sqrt ((1 - b) * x / (1 - x))

private theorem rescale_sq {b x : ℝ} (hb : b < 1) (hx : x ∈ Ioo 0 1) :
    rescale b x ^ 2 = (1 - b) * x / (1 - x) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) hx.1.le) (sub_nonneg.mpr hx.2.le))

private theorem rescale_pos {b x : ℝ} (hb : b < 1) (hx : x ∈ Ioo 0 1) :
    0 < rescale b x :=
  Real.sqrt_pos_of_pos (div_pos (mul_pos (sub_pos.mpr hb) hx.1) (sub_pos.mpr hx.2))

private theorem rescale_inj {b : ℝ} (hb : b < 1) : InjOn (rescale b) (Ioo 0 1) := by
  intro x hx y hy hxy
  have h := congrArg (fun z : ℝ => z ^ 2) hxy
  rw [rescale_sq hb hx, rescale_sq hb hy] at h
  have hx1 := (sub_pos.mpr hx.2).ne'
  have hy1 := (sub_pos.mpr hy.2).ne'
  field_simp [hx1, hy1] at h
  linarith [h]

private theorem rescale_image {b : ℝ} (hb : b < 1) :
    rescale b '' Ioo 0 1 = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact rescale_pos hb hx
  · intro hu
    have hu0 : 0 < u := hu
    let d := 1 - b
    have hd : 0 < d := sub_pos.mpr hb
    let x := u^2 / (d + u^2)
    have hden : 0 < d + u^2 := by positivity
    have hx : x ∈ Ioo 0 1 := ⟨by dsimp [x]; positivity, by
      dsimp [x]; exact (div_lt_one hden).2 (by linarith)⟩
    refine ⟨x, hx, ?_⟩
    have hp := rescale_pos hb hx
    have hsq := rescale_sq hb hx
    have heq : d * x / (1 - x) = u ^ 2 := by
      dsimp [x]
      have hsub : 1 - u ^ 2 / (d + u ^ 2) = d / (d + u ^ 2) := by
        field_simp [hden.ne']
        ring
      rw [hsub]
      field_simp [hd.ne', hden.ne']
    rw [show 1-b = d from rfl, heq] at hsq
    nlinarith [sq_nonneg (rescale b x - u), mul_pos hp hu0]

private theorem hasDerivAt_rescale {b x : ℝ} (hb : b < 1) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (rescale b)
      ((1 - b) / (2 * rescale b x * (1 - x) ^ 2)) x := by
  have hx1 := sub_pos.mpr hx.2
  have hnum := (hasDerivAt_id x).const_mul (1 - b)
  have hden : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    simpa [Pi.sub_def, id] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hd := hnum.div hden hx1.ne'
  have hd' : HasDerivAt (fun y : ℝ => (1 - b) * y / (1-y))
      ((1 - b) / (1 - x) ^ 2) x := by
    convert hd using 1
    · rfl
    · dsimp [id]
      ring
  have hpos := div_pos (mul_pos (sub_pos.mpr hb) hx.1) hx1
  convert hd'.sqrt hpos.ne' using 1
  · rfl
  · have hp := rescale_pos hb hx
    dsimp [rescale] at hp ⊢
    field_simp [hx1.ne', hp.ne']

private theorem rescale_kernel (n : ℕ) {b x : ℝ}
    (hb : b ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    (1 - b) / (2 * rescale b x * (1 - x) ^ 2) * kernel n b (rescale b x) =
      (Real.sqrt (1 - b) / (2 * (1 - b) ^ n)) *
        (Real.sqrt x * (1 - x) ^ ((n : ℝ) + 1/2) / (1 - b*x)^2) := by
  have hd : 0 < 1-b := sub_pos.mpr hb.2
  have ht : 0 < 1-x := sub_pos.mpr hx.2
  have hu := rescale_pos hb.2 hx
  have hbx : 0 < 1-b*x := by
    have h := mul_le_mul_of_nonneg_right hb.2.le hx.1.le
    linarith
  have hts : 0 < Real.sqrt (1-x) := Real.sqrt_pos_of_pos ht
  have htsq : Real.sqrt (1-x) ^ 2 = 1-x := Real.sq_sqrt ht.le
  have hpow : (1-x) ^ ((n : ℝ) + 1/2) = (1-x)^n * Real.sqrt (1-x) := by
    rw [Real.rpow_add ht, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hbase : 1 + rescale b x ^ 2 = (1-b*x)/(1-x) := by
    rw [rescale_sq hb.2 hx]
    field_simp [ht.ne']
    ring
  have hgap : 1 + rescale b x ^ 2 - b = (1-b)/(1-x) := by
    rw [hbase]
    field_simp [ht.ne']
    ring
  have hrescale : rescale b x = Real.sqrt (1-b) * Real.sqrt x / Real.sqrt (1-x) := by
    unfold rescale
    rw [Real.sqrt_div (mul_nonneg hd.le hx.1.le), Real.sqrt_mul hd.le]
  unfold kernel
  rw [hgap, hbase, inv_div, div_pow, div_pow, hpow]
  rw [show rescale b x ^ 2 = rescale b x * rescale b x by ring]
  field_simp [hd.ne', ht.ne', hu.ne', hbx.ne']
  rw [hrescale]
  field_simp [hts.ne']
  rw [pow_succ, pow_succ]
  rw [pow_one, ← pow_two, htsq, pow_succ]
  ring

private theorem kernel_integral_rescale (n : ℕ) {b : ℝ} (hb : b ∈ Ioo 0 1) :
    (∫ u in Ioi (0 : ℝ), kernel n b u) =
      (Real.sqrt (1-b) / (2 * (1-b)^n)) *
        ∫ x : ℝ in 0..1, Real.sqrt x * (1 - x) ^ ((n : ℝ) + 1/2) / (1-b*x)^2 := by
  rw [← rescale_image hb.2, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hx => (hasDerivAt_rescale hb.2 hx).hasDerivWithinAt) (rescale_inj hb.2),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hpositive := div_pos (sub_pos.mpr hb.2)
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (rescale_pos hb.2 hx))
      (pow_pos (sub_pos.mpr hx.2) 2))
  rw [abs_of_pos hpositive, smul_eq_mul]
  exact rescale_kernel n hb hx

private theorem iteratedDeriv_inverse_root_sq (n : ℕ) {b : ℝ} (hb : b ∈ Ioo 0 1) :
    iteratedDeriv n (fun x : ℝ => ((1 + Real.sqrt (1-x))⁻¹)^2) b =
      (4 / Real.pi) * (n.factorial : ℝ) * ∫ u in Ioi (0 : ℝ), kernel n b u := by
  induction n generalizing b with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [kernel_zero_integral hb]
    field_simp [Real.pi_ne_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun x : ℝ => ((1 + Real.sqrt (1-x))⁻¹)^2)
        =ᶠ[𝓝 b] fun x => (4 / Real.pi) * (n.factorial : ℝ) *
          ∫ u in Ioi (0 : ℝ), kernel n x u := by
      filter_upwards [Ioo_mem_nhds hb.1 hb.2] with x hx using ih hx
    rw [heq.deriv_eq]
    rw [((hasDerivAt_kernel_integral n hb.2).const_mul _).deriv, Nat.factorial_succ]
    push_cast
    ring

private theorem even_derivative_formula {n : ℕ} (hn : Even n) {b : ℝ} (hb : b ∈ Ioo 0 1) :
    iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel b =
      (n.factorial : ℝ) / b ^ (n + 2) * (4 * (n + 1 : ℝ) - 2 * b) -
      (2 / Real.pi) * (n.factorial : ℝ) * (Real.sqrt (1-b) / (1-b)^n) *
      (∫ x : ℝ in 0..1, Real.sqrt x * (1 - x) ^ ((n : ℝ) + 1/2) / (1-b*x)^2) := by
  open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples in
  rw [iteratedDeriv_kernel n hb, hn.neg_one_pow, one_mul]
  have hterm :
      D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.term 0 2 =
        fun x : ℝ => ((1 + Real.sqrt (1-x))⁻¹)^2 := by
    funext x
    unfold D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.term
    rw [pow_zero, one_mul]
    rfl
  rw [hterm, iteratedDeriv_inverse_root_sq n hb, kernel_integral_rescale n hb,
    show (-2 - (n : ℤ)) = -((n + 2 : ℕ) : ℤ) by push_cast; omega,
    zpow_neg, zpow_natCast]
  ring

private theorem density_sandwich (n : ℕ) (hn : 2 ≤ n) {b x : ℝ}
    (hb : b ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let density := Real.sqrt x * (1 - x) ^ ((n : ℝ) + 1 / 2) / (1 - b * x) ^ 2
    Real.sqrt x * (1 - x) ^ (n + 1) ≤ density ∧
      density ≤ Real.sqrt x * (1 - x) ^ (n - 2) := by
  dsimp only
  have ht : 0 < 1 - x := sub_pos.mpr hx.2
  have ht1 : 1 - x ≤ 1 := sub_le_self _ hx.1.le
  have hbx_nonneg : 0 ≤ b * x := mul_nonneg hb.1.le hx.1.le
  have hbx_le : b * x ≤ x := by simpa using mul_le_mul_of_nonneg_right hb.2.le hx.1.le
  have hden_lo : 1 - x ≤ 1 - b * x := sub_le_sub_left hbx_le 1
  have hden_pos : 0 < 1 - b * x := ht.trans_le hden_lo
  have hden_hi : 1 - b * x ≤ 1 := sub_le_self _ hbx_nonneg
  have hden_sq_pos : 0 < (1 - b * x) ^ 2 := pow_pos hden_pos _
  have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hlower :
      (1 - x) ^ (n + 1) ≤ (1 - x) ^ ((n : ℝ) + 1 / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht1
    push_cast
    linarith
  have hupper : (1 - x) ^ ((n : ℝ) + 1 / 2) ≤ (1 - x) ^ n := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht1
    linarith
  constructor
  · apply (le_div_iff₀ hden_sq_pos).2
    calc
      Real.sqrt x * (1 - x) ^ (n + 1) * (1 - b * x) ^ 2
          ≤ Real.sqrt x * (1 - x) ^ (n + 1) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hsqrt (pow_nonneg ht.le _))
            simpa using pow_le_pow_left₀ hden_pos.le hden_hi 2
      _ ≤ Real.sqrt x * (1 - x) ^ ((n : ℝ) + 1 / 2) := by
        simpa using mul_le_mul_of_nonneg_left hlower hsqrt
  · apply (div_le_iff₀ hden_sq_pos).2
    calc
      Real.sqrt x * (1 - x) ^ ((n : ℝ) + 1 / 2)
          ≤ Real.sqrt x * (1 - x) ^ n := mul_le_mul_of_nonneg_left hupper hsqrt
      _ = Real.sqrt x * (1 - x) ^ (n - 2) * (1 - x) ^ 2 := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
      _ ≤ Real.sqrt x * (1 - x) ^ (n - 2) * (1 - b * x) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hden_lo 2)
          (mul_nonneg hsqrt (pow_nonneg ht.le _))

private theorem beta_sqrt (n : ℕ) :
    Complex.betaIntegral (3 / 2) ((n : ℂ) + 1) =
      (↑(∫ x : ℝ in 0..1, Real.sqrt x * (1 - x) ^ n) : ℂ) := by
  rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  dsimp only
  rw [Complex.ofReal_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.1]
  rw [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel_right,
    Complex.cpow_natCast]
  congr 2
  norm_num

private theorem tendsto_integer_beta : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) *
      (∫ x : ℝ in 0..1, Real.sqrt x * (1 - x) ^ n)) atTop
    (𝓝 (Real.sqrt Real.pi / 2)) := by
  have hGamma : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [← hGamma]
  have hlim := Complex.GammaSeq_tendsto_Gamma (3 / 2)
  have hreal := (Complex.continuous_re.tendsto (Complex.Gamma (3 / 2))).comp hlim
  convert hreal using 1
  · ext n
    change _ = (Complex.GammaSeq (3 / 2) n).re
    rw [Complex.GammaSeq_eq_betaIntegral_of_re_pos (by norm_num) n, beta_sqrt]
    have hpow : (n : ℂ) ^ (3 / 2 : ℂ) = (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_ofNat] using
        (Complex.ofReal_cpow (Nat.cast_nonneg n) (3 / 2)).symm
    rw [hpow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal, Complex.ofReal_re]

private def betaControl (n : ℕ) (b x : ℝ) : ℝ :=
  Real.sqrt x * (1 - x) ^ ((n : ℝ) + 1 / 2) / (1 - b * x) ^ 2

private theorem integral_sandwich (n : ℕ) (hn : 2 ≤ n) {b : ℝ} (hb : b ∈ Ioo 0 1) :
    (∫ x : ℝ in 0..1, Real.sqrt x * (1 - x) ^ (n + 1)) ≤
      (∫ x : ℝ in 0..1, betaControl n b x) ∧
    (∫ x : ℝ in 0..1, betaControl n b x) ≤
      (∫ x : ℝ in 0..1, Real.sqrt x * (1 - x) ^ (n - 2)) := by
  have hcontinuous : ContinuousOn (betaControl n b) (Icc 0 1) := by
    unfold betaControl
    refine ((Real.continuous_sqrt.continuousOn).mul
      ((continuous_const.sub continuous_id).continuousOn.rpow_const
        (fun _ _ => Or.inr (by positivity)))).div
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).continuousOn ?_
    intro x hx
    have hxle : b * x ≤ b * 1 := mul_le_mul_of_nonneg_left hx.2 hb.1.le
    exact pow_ne_zero _ (sub_ne_zero.mpr (by linarith [hb.2]))
  have hi : IntervalIntegrable (betaControl n b) volume 0 1 :=
    hcontinuous.intervalIntegrable_of_Icc zero_le_one
  have hint (k : ℕ) :
      IntervalIntegrable (fun x : ℝ => Real.sqrt x * (1 - x) ^ k) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => Real.sqrt x * (1 - x) ^ k)).intervalIntegrable 0 1
  exact ⟨intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hint _) hi
      (fun _ hx => (density_sandwich n hn hb hx).1),
    intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi (hint _)
      (fun _ hx => (density_sandwich n hn hb hx).2)⟩

private theorem tendsto_shifted_integer_beta (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) *
        (∫ x : ℝ in 0..1, Real.sqrt x * (1 - x) ^ (n + k))) atTop
      (𝓝 (Real.sqrt Real.pi / 2)) := by
  have hratio := tendsto_natCast_div_add_atTop (k : ℝ)
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) / (n + k)) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
    simpa using hratio.rpow_const (Or.inl one_ne_zero)
  have hshift := tendsto_integer_beta.comp (tendsto_add_atTop_nat k)
  rw [← one_mul (Real.sqrt Real.pi / 2)]
  refine (hpow.mul hshift).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hpos : 0 < ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hn k
  simp only [Function.comp_apply]
  rw [Nat.cast_add] at hpos ⊢
  rw [Real.div_rpow (Nat.cast_nonneg _) hpos.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']

private theorem tendsto_beta_control (b : ℕ → ℝ) (hb : ∀ n, b n ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) *
        (∫ x : ℝ in 0..1, betaControl n (b n) x)) atTop
      (𝓝 (Real.sqrt Real.pi / 2)) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  have hscale : Tendsto (fun n : ℕ => (((n : ℝ) + 2) / n) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (2 : ℝ)).inv₀ one_ne_zero
    simpa only [inv_one, inv_div, Real.one_rpow] using h.rpow_const (Or.inl (by simp))
  have hbound (k : ℕ) :
      Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ (3 / 2 : ℝ) *
          (∫ x : ℝ in 0..1, Real.sqrt x * (1 - x) ^ (n + k))) atTop
        (𝓝 (Real.sqrt Real.pi / 2)) := by
    rw [← one_mul (Real.sqrt Real.pi / 2)]
    refine (hscale.mul (tendsto_shifted_integer_beta k)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.div_rpow (by positivity) hpos.le, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hbound 3) (hbound 0)
  · intro n
    simp only [Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (integral_sandwich (n + 2) (by omega) (hb _)).1
      (by positivity)
  · intro n
    simp only [Nat.cast_add, Nat.cast_ofNat, add_zero]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Nat.add_sub_cancel] using (integral_sandwich (n + 2) (by omega) (hb _)).2)
      (by positivity)

private theorem term_zero_two :
    term 0 2 = fun x : ℝ => ((1 + Real.sqrt (1 - x))⁻¹) ^ 2 := by
  funext x
  unfold term
  rw [pow_zero, one_mul]
  rfl

/-- For every sequence of interior depths, the normalized derivative of the
square-root branch converges to the same constant. -/
theorem tendsto_normalized_sqrt_branch_derivative (b : ℕ → ℝ)
    (hb : ∀ n, b n ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (3 / 2 : ℝ) * ((1 - b n) ^ n / Real.sqrt (1 - b n)) *
      (iteratedDeriv n (term 0 2) (b n) / (n.factorial : ℝ))) atTop
      (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  have hconst : (2 / Real.pi) * (Real.sqrt Real.pi / 2) = 1 / Real.sqrt Real.pi := by
    have hsq := Real.sq_sqrt Real.pi_pos.le
    field_simp [hp.ne', Real.pi_ne_zero]
    nlinarith
  rw [← hconst]
  refine ((tendsto_beta_control b hb).const_mul (2 / Real.pi)).congr ?_
  intro n
  rw [term_zero_two, iteratedDeriv_inverse_root_sq n (hb n), kernel_integral_rescale n (hb n)]
  unfold betaControl
  generalize (∫ x : ℝ in 0..1,
    Real.sqrt x * (1 - x) ^ ((n : ℝ) + 1 / 2) / (1 - b n * x) ^ 2) = integralValue
  have hd := sub_pos.mpr (hb n).2
  have hs := Real.sqrt_pos_of_pos hd
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  field_simp [hd.ne', hs.ne', hn.ne', Real.pi_ne_zero]
  ring

private def normalizedBranch (n : ℕ) (b : ℝ) : ℝ :=
  (n : ℝ) ^ (3 / 2 : ℝ) * ((1 - b) ^ n / Real.sqrt (1 - b)) *
    (iteratedDeriv n (term 0 2) b / (n.factorial : ℝ))

private def scaledOddsPower (n : ℕ) (b : ℝ) : ℝ :=
  (b / (1 - b)) ^ n / (n : ℝ) ^ (5 / 2 : ℝ)

private def evenPole (n : ℕ) (b : ℝ) : ℝ :=
  (4 * (n + 1 : ℝ) - 2 * b) / n

private def normalizedBranchFactor (n : ℕ) (b : ℝ) : ℝ :=
  b ^ 2 * Real.sqrt (1-b) * normalizedBranch n b

private theorem scaled_even_derivative {n : ℕ} (hn : Even n) (hnPos : 0 < n)
    {b : ℝ} (hb : b ∈ Ioo 0 1) :
    (b ^ (n+2) / ((n.factorial : ℝ) * n)) *
        iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel b =
      evenPole n b - scaledOddsPower n b * normalizedBranchFactor n b := by
  open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples in
  rw [iteratedDeriv_kernel n hb, hn.neg_one_pow, one_mul]
  unfold evenPole scaledOddsPower normalizedBranchFactor normalizedBranch
  rw [show (-2 - (n : ℤ)) = -((n + 2 : ℕ) : ℤ) by push_cast; omega,
    zpow_neg, zpow_natCast, div_pow,
    show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, pow_add]
  have hN : (0 : ℝ) < n := by exact_mod_cast hnPos
  rw [Real.rpow_add hN, Real.rpow_one]
  have hd := sub_pos.mpr hb.2
  have hs := Real.sqrt_pos_of_pos hd
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  generalize iteratedDeriv n (term 0 2) b = branchDerivative
  field_simp [hb.1.ne', hd.ne', hs.ne', hf.ne', hN.ne',
    (Real.rpow_pos_of_pos hN _).ne']

private theorem tendsto_evenPole (b : ℕ → ℝ) (hb : ∀ n, b n ∈ Ioo 0 1) :
    Tendsto (fun n => evenPole n (b n)) atTop (𝓝 4) := by
  have h : Tendsto (fun n : ℕ => (4 - 2 * b n) / n) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := 4) ?_ ?_
      tendsto_natCast_atTop_atTop
    · exact Eventually.of_forall (fun n => by linarith [(hb n).2])
    · exact Eventually.of_forall (fun n => by linarith [(hb n).1])
  have h' := h.const_add 4
  rw [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  unfold evenPole
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp [hN.ne']
  ring


private theorem tendsto_scaled_power_zero {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => q ^ n / (n : ℝ) ^ (5 / 2 : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1)
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : 1 ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow hN (by norm_num)
    exact div_le_self (pow_nonneg hq _) hpow

private theorem tendsto_scaled_power_top {q : ℝ} (hq1 : 1 < q) :
    Tendsto (fun n : ℕ => q ^ n / (n : ℝ) ^ (5 / 2 : ℝ)) atTop atTop := by
  have hq := zero_lt_one.trans hq1
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 2 : ℝ) / q^n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_pow_const_div_const_pow_of_one_lt 3 hq1)
    · exact Eventually.of_forall (fun _ => by positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply div_le_div_of_nonneg_right _ (pow_nonneg hq.le _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have h' : Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 2 : ℝ) / q^n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (Real.rpow_pos_of_pos hN _) (pow_pos hq _)
  simpa only [Pi.inv_def, inv_div] using h'.inv_tendsto_nhdsGT_zero


private theorem tendsto_branchFactor {b : ℕ → ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hb : ∀ n, b n ∈ Ioo 0 1) {c : ℝ} (hlim : Tendsto b l (𝓝 c)) :
    Tendsto (fun n => normalizedBranchFactor n (b n)) l
      (𝓝 (c^2 * Real.sqrt (1-c) * (1 / Real.sqrt Real.pi))) := by
  exact ((hlim.pow 2).mul ((tendsto_const_nhds.sub hlim).sqrt)).mul
    ((tendsto_normalized_sqrt_branch_derivative b hb).mono_left hl)

private theorem eventually_derivative_pos {b : ℝ} (hb : b ∈ Ioo 0 1) (hbHalf : b < 1/2) :
    ∀ᶠ n : ℕ in atTop, Even n →
      0 < iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel b := by
  have hq : 0 < b / (1-b) := div_pos hb.1 (sub_pos.mpr hb.2)
  have hq1 : b / (1-b) < 1 := (div_lt_one (sub_pos.mpr hb.2)).2 (by linarith)
  have hbranch := tendsto_branchFactor (b := fun _ => b) le_rfl
    (fun _ => hb) tendsto_const_nhds
  have h := (tendsto_evenPole (fun _ => b) (fun _ => hb)).sub
    ((tendsto_scaled_power_zero hq.le hq1).mul hbranch)
  rw [zero_mul, sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 4)),
    eventually_gt_atTop (0 : ℕ)] with n hs hn heven
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  change 0 < evenPole n b - scaledOddsPower n b * normalizedBranchFactor n b at hs
  rw [← scaled_even_derivative heven hn hb] at hs
  exact pos_of_mul_pos_right hs (div_nonneg (pow_nonneg hb.1.le _) (mul_nonneg hf.le hn'.le))

private theorem eventually_derivative_neg {b : ℝ} (hb : b ∈ Ioo 0 1) (hbHalf : 1/2 < b) :
    ∀ᶠ n : ℕ in atTop, Even n →
      iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel b < 0 := by
  have hq1 : 1 < b / (1-b) :=
    (lt_div_iff₀ (sub_pos.mpr hb.2)).2 (by linarith)
  have hbranch := tendsto_branchFactor (b := fun _ => b) le_rfl
    (fun _ => hb) tendsto_const_nhds
  have hc : 0 < b^2 * Real.sqrt (1-b) * (1 / Real.sqrt Real.pi) :=
    mul_pos (mul_pos (pow_pos hb.1 _) (Real.sqrt_pos_of_pos (sub_pos.mpr hb.2)))
      (one_div_pos.mpr (Real.sqrt_pos_of_pos Real.pi_pos))
  have hterm := (tendsto_scaled_power_top hq1).atTop_mul_pos hc hbranch
  have hpole := tendsto_evenPole (fun _ => b) (fun _ => hb)
  filter_upwards [hpole.eventually (gt_mem_nhds (by norm_num : (4 : ℝ) < 5)),
    hterm.eventually_ge_atTop 5, eventually_gt_atTop (0 : ℕ)] with n hP hT hn heven
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h : evenPole n b - scaledOddsPower n b * normalizedBranchFactor n b < 0 :=
    sub_neg.mpr (hP.trans_le hT)
  rw [← scaled_even_derivative heven hn hb] at h
  exact neg_of_mul_neg_right h (div_nonneg (pow_nonneg hb.1.le _) (mul_nonneg hf.le hn'.le))


private theorem tendsto_even_root_depth {l : Filter ℕ} (hl : l ≤ atTop)
    {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioo 0 1)
    (heven : ∀ᶠ n in l, Even n)
    (hroot : ∀ᶠ n in l,
      iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel
        (b n) = 0)
    (hanti : ∀ n, Even n → StrictAntiOn
      (iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel)
      (Ioo 0 1)) : Tendsto b l (𝓝 (1 / 2)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let r := (max 0 a + 1/2) / 2
    have hmax : max 0 a < (1 : ℝ)/2 := max_lt (by norm_num) ha
    have hrHalf : r < 1/2 := by dsimp [r]; linarith
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith [le_max_left 0 a],
      by linarith⟩
    have har : a < r := by dsimp [r]; linarith [le_max_right 0 a]
    filter_upwards [heven, hroot, hl (eventually_derivative_pos hr hrHalf)] with n hn hz hp
    apply har.trans
    by_contra! hle
    have h := (hanti n hn).antitoneOn (hb n) hr hle
    linarith [hp hn]
  · intro a ha
    let r := (min a 1 + 1/2) / 2
    have hmin : (1 : ℝ)/2 < min a 1 := lt_min ha (by norm_num)
    have hrHalf : 1/2 < r := by dsimp [r]; linarith
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by dsimp [r]; linarith [min_le_right a 1]⟩
    have hra : r < a := by dsimp [r]; linarith [min_le_left a 1]
    filter_upwards [heven, hroot, hl (eventually_derivative_neg hr hrHalf)] with n hn hz hp
    apply lt_trans _ hra
    by_contra! hle
    have h := (hanti n hn).antitoneOn hr (hb n) hle
    linarith [hp hn]


private theorem tendsto_scaledOddsPower_at_roots {l : Filter ℕ} (hl : l ≤ atTop)
    {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioo 0 1)
    (heven : ∀ᶠ n in l, Even n)
    (hroot : ∀ᶠ n in l,
      iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel
        (b n) = 0)
    (hbLim : Tendsto b l (𝓝 (1 / 2))) :
    Tendsto (fun n => scaledOddsPower n (b n)) l (𝓝 (16 * Real.sqrt (2 * Real.pi))) := by
  let c : ℝ := (1/2 : ℝ)^2 * Real.sqrt (1-1/2) * (1 / Real.sqrt Real.pi)
  have hhalf : (0 : ℝ) < 1-1/2 := by norm_num
  have hc : 0 < c := by
    unfold c
    positivity
  have hcEval : 4 / c = 16 * Real.sqrt (2 * Real.pi) := by
    unfold c
    rw [show (1 - (1 : ℝ) / 2) = (1 : ℝ) / 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos_of_pos Real.pi_pos).ne']
    <;> ring
  have hfactor : Tendsto (fun n => normalizedBranchFactor n (b n)) l (𝓝 c) :=
    tendsto_branchFactor hl hb hbLim
  rw [← hcEval]
  refine (((tendsto_evenPole b hb).mono_left hl).div hfactor hc.ne').congr' ?_
  filter_upwards [heven, hroot, hl (eventually_gt_atTop (0 : ℕ)),
    hfactor.eventually (Ioi_mem_nhds hc)] with n hn hz hnPos hf
  have h := scaled_even_derivative hn hnPos (hb n)
  rw [hz, mul_zero] at h
  exact (div_eq_iff (ne_of_gt hf)).2 (sub_eq_zero.mp h.symm)


private theorem tendsto_logOdds_at_roots {l : Filter ℕ} (hl : l ≤ atTop)
    {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioo 0 1)
    (heven : ∀ᶠ n in l, Even n)
    (hroot : ∀ᶠ n in l,
      iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel
        (b n) = 0)
    (hbLim : Tendsto b l (𝓝 (1 / 2))) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log (b n / (1-b n)) -
        (5/2 : ℝ) * Real.log n) l (𝓝 (Real.log (16 * Real.sqrt (2 * Real.pi)))) := by
  have hp : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos_of_pos (mul_pos (by norm_num) Real.pi_pos)
  have hpos : 0 < 16 * Real.sqrt (2 * Real.pi) := by positivity
  have h := (Real.continuousAt_log hpos.ne').tendsto.comp
    (tendsto_scaledOddsPower_at_roots hl hb heven hroot hbLim)
  refine h.congr' ?_
  filter_upwards [hl (eventually_gt_atTop (0 : ℕ))] with n hn
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < b n / (1-b n) := div_pos (hb n).1 (sub_pos.mpr (hb n).2)
  dsimp [Function.comp_def, scaledOddsPower]
  rw [Real.log_div (pow_pos hq _).ne' (Real.rpow_pos_of_pos hN _).ne',
    Real.log_pow, Real.log_rpow hN]

private theorem log_odds_remainder {b z : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hz : z = Real.log (b/(1-b))) (hzSmall : |z| ≤ 1) :
    |4*(b-1/2)-z| ≤ 4*z^2 := by
  have hb' : 0 < 1-b := sub_pos.2 hb.2
  have hexp : Real.exp z = b/(1-b) := hz ▸ Real.exp_log (div_pos hb.1 hb')
  have he : 0 < Real.exp z := Real.exp_pos z
  have hDen : 0 < 1+Real.exp z := by positivity
  have hEq : 4*(b-1/2)-z =
      (2*(Real.exp z - 1 - z) - z*(Real.exp z - 1))/(1+Real.exp z) := by
    apply (eq_div_iff hDen.ne').2
    rw [hexp]
    field_simp [hb'.ne']
    ring
  rw [hEq, abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
  calc
    _ ≤ |2*(Real.exp z-1-z)| + |z*(Real.exp z-1)| := abs_sub _ _
    _ ≤ 2*z^2 + |z| * (2*|z|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.abs_exp_sub_one_sub_id_le hzSmall) (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hzSmall) (abs_nonneg z))
    _ = 4*z^2 := by
      rw [show |z| * (2*|z|) = 2*|z| ^ 2 by ring, sq_abs]
      ring
    _ ≤ 4*z^2*(1+Real.exp z) := by nlinarith [mul_nonneg he.le (sq_nonneg z)]

private theorem tendsto_log_div_sqrt : Tendsto
    (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  simp only [Real.sqrt_eq_rpow]
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).1
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h
  exact False.elim ((Real.rpow_pos_of_pos hx (1/2)).ne' h)

private theorem tendsto_centered_log_odds_transfer {ι : Type*} {l : Filter ι}
    {scale b z : ι → ℝ} {A L : ℝ} (hScale : Tendsto scale l atTop)
    (hb : ∀ᶠ i in l, b i ∈ Ioo (0 : ℝ) 1)
    (hz : ∀ᶠ i in l, z i = Real.log (b i/(1-b i)))
    (h : Tendsto (fun i => scale i * z i - A*Real.log (scale i)) l (𝓝 L)) :
    Tendsto (fun i => scale i * (b i-1/2) - (A/4)*Real.log (scale i)) l (𝓝 (L/4)) := by
  have hPos : ∀ᶠ i in l, 0 < scale i := hScale.eventually (eventually_gt_atTop 0)
  have hSqrt : Tendsto (fun i => Real.sqrt (scale i)) l atTop :=
    Real.tendsto_sqrt_atTop.comp hScale
  have hSqrtZ : Tendsto (fun i => Real.sqrt (scale i)*z i) l (𝓝 0) := by
    have hLog := (tendsto_log_div_sqrt.comp hScale).const_mul A
    have hCombined := (h.div_atTop hSqrt).add hLog
    rw [mul_zero, add_zero] at hCombined
    refine hCombined.congr' ?_
    filter_upwards [hPos] with i hi
    change (scale i * z i - A*Real.log (scale i))/Real.sqrt (scale i) +
      A*(Real.log (scale i)/Real.sqrt (scale i)) = Real.sqrt (scale i)*z i
    have hi' := Real.sqrt_pos.2 hi
    field_simp [hi'.ne']
    rw [Real.sq_sqrt hi.le]
    ring
  have hZ : Tendsto z l (𝓝 0) := by
    refine (hSqrtZ.div_atTop hSqrt).congr' ?_
    filter_upwards [hPos] with i hi
    exact mul_div_cancel_left₀ (z i) (Real.sqrt_pos.2 hi).ne'
  have hSmall : ∀ᶠ i in l, |z i| ≤ 1 := by
    have hAbs : Tendsto (fun i => |z i|) l (𝓝 0) := by simpa using hZ.abs
    exact (hAbs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun _ hi => le_of_lt hi
  have hSquared : Tendsto (fun i => scale i * (z i)^2) l (𝓝 0) := by
    have hT := hSqrtZ.pow 2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hT
    refine hT.congr' ?_
    filter_upwards [hPos] with i hi
    rw [mul_pow, Real.sq_sqrt hi.le]
  have hRemainder : Tendsto (fun i => scale i * (4*(b i-1/2)-z i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun i => 4*(scale i * (z i)^2))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hPos, hb, hz, hSmall] with i hpi hbi hzi hsi
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpi]
      calc
        _ ≤ scale i * (4*(z i)^2) :=
          mul_le_mul_of_nonneg_left (log_odds_remainder hbi hzi hsi) hpi.le
        _ = 4*(scale i*(z i)^2) := by ring
    · simpa using hSquared.const_mul 4
  have hFinal := (h.add hRemainder).div_const 4
  rw [add_zero] at hFinal
  refine hFinal.congr' (Eventually.of_forall fun i => ?_)
  dsimp
  ring


private theorem tendsto_even_root_first_order {l : Filter ℕ} (hl : l ≤ atTop)
    {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioo 0 1)
    (heven : ∀ᶠ n in l, Even n)
    (hroot : ∀ᶠ n in l,
      iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel
        (b n) = 0)
    (hanti : ∀ n, Even n → StrictAntiOn
      (iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel)
      (Ioo 0 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (b n - 1 / 2) -
        (5 / 8 : ℝ) * Real.log n) l (𝓝 (Real.log (16 * Real.sqrt (2 * Real.pi)) / 4)) := by
  have hbLim := tendsto_even_root_depth hl hb heven hroot hanti
  have hlog := tendsto_logOdds_at_roots hl hb heven hroot hbLim
  have h := tendsto_centered_log_odds_transfer (tendsto_natCast_atTop_atTop.mono_left hl)
    (Eventually.of_forall hb) (Eventually.of_forall (fun _ => rfl)) hlog
  simpa only [show (5 / 2 : ℝ) / 4 = 5 / 8 by norm_num] using h


open D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth (derivative_strictAnti)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel_even_derivative_root)

/-- The order-n derivative has a unique interior zero for every positive even n. -/
theorem kernel_even_unique_root (n : ℕ) (hn : Even n) (hnPos : 0 < n) :
    ∃! b : ℝ, b ∈ Ioo 0 1 ∧
      iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel b = 0 := by
  obtain ⟨b, hb, hzero⟩ := kernel_even_derivative_root hn hnPos
  refine ⟨b, ⟨hb, hzero⟩, ?_⟩
  intro c hc
  exact (derivative_strictAnti hn).injOn hc.1 hb (hc.2.trans hzero.symm)

/-- Select the interior derivative zero at positive even orders. -/
def threshold (n : ℕ) : ℝ :=
  if h : Even n ∧ 0 < n then (kernel_even_unique_root n h.1 h.2).exists.choose
  else 1 / 2

private theorem threshold_mem (n : ℕ) : threshold n ∈ Ioo 0 1 := by
  unfold threshold
  split
  · rename_i h
    exact (kernel_even_unique_root n h.1 h.2).exists.choose_spec.1
  · norm_num

theorem threshold_derivative_eq_zero {n : ℕ} (hn : Even n) (hnPos : 0 < n) :
    iteratedDeriv n D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel
      (threshold n) = 0 := by
  unfold threshold
  rw [dif_pos ⟨hn, hnPos⟩]
  exact (kernel_even_unique_root n hn hnPos).exists.choose_spec.2

/-- The positive even derivative orders give the centered depth limit. -/
theorem threshold_asymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) * (threshold n - 1 / 2) -
        (5 / 8 : ℝ) * Real.log n)
      (atTop ⊓ 𝓟 {n : ℕ | Even n}) (𝓝 (Real.log (16 * Real.sqrt (2 * Real.pi)) / 4)) := by
  have heven : ∀ᶠ n : ℕ in (atTop ⊓ 𝓟 {n : ℕ | Even n}), Even n :=
    mem_inf_of_right (mem_principal_self _)
  apply tendsto_even_root_first_order inf_le_left threshold_mem heven
    (hanti := fun _ hn => derivative_strictAnti hn)
  filter_upwards [heven, mem_inf_of_left (eventually_gt_atTop (0 : ℕ))] with n hn hpos
  exact threshold_derivative_eq_zero hn hpos

end D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic
