/- GID: D5/S3/Analytic/ShiftedXiPoisson/MultiplicityAbelComposition
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/MultiplicityAbelComposition
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Gamma.Beta]
   utility: none
   digest: Compose the Abel kernel and identify the Nyman multiplicity profile integral. -/

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/-!
The Abel transform with kernel (r − y)^(-1/2) composes with itself to ordinary integration
times π. The Nyman multiplicity profile has an integrable first-moment majorant for the
input of this composition. Its deficit integral identifies the first transform by a
half-line substitution.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Interval

namespace D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition

private noncomputable def arcsineKernel (t : ℝ) : ℝ :=
  (Real.sqrt t * Real.sqrt (1 - t))⁻¹

private lemma arcsineKernel_beta (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (arcsineKernel t : ℂ) =
      (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) := by
  rw [arcsineKernel, Complex.ofReal_inv, Complex.ofReal_mul]
  have hs : 0 ≤ 1 - t := by linarith [ht.2]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow hs, Complex.ofReal_sub, Complex.ofReal_one, mul_inv]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← Complex.cpow_neg, ← Complex.cpow_neg]
  norm_num

private lemma arcsineKernel_normalized :
    IntervalIntegrable arcsineKernel volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, arcsineKernel t) = Real.pi := by
  have hbeta : Complex.betaIntegral (1 / 2) (1 / 2) = (Real.pi : ℂ) := by
    have hhalf : 0 < ((1 / 2 : ℂ)).re := by norm_num [Complex.div_re]
    have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hhalf hhalf
    rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.Gamma_one, one_mul,
      Complex.Gamma_one_half_eq, ← Complex.cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero),
      show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one] at h
    exact h.symm
  have hhalf : 0 < ((1 / 2 : ℂ)).re := by norm_num [Complex.div_re]
  have hbetaInt := Complex.betaIntegral_convergent hhalf hhalf
  have h₀ : (0 : ℝ) ≤ 1 := zero_le_one
  have hcongr : (fun t : ℝ => (arcsineKernel t : ℂ)) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - 1) *
        (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact arcsineKernel_beta t ht
  have hIntC : IntegrableOn (fun t : ℝ => (arcsineKernel t : ℂ)) (Ioo 0 1) := by
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₀).mp hbetaInt).congr hcongr.symm
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h₀).mpr
    exact hIntC.re
  · apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal, ← hbeta, Complex.betaIntegral]
    simp only [intervalIntegral.integral_of_le h₀, ← restrict_Ioo_eq_restrict_Ioc]
    exact integral_congr_ae hcongr

private noncomputable def sectionKernel (y z r : ℝ) : ℝ :=
  (Real.sqrt (r - y) * Real.sqrt (z - r))⁻¹

private lemma sectionKernel_normalized {y z : ℝ} (hyz : y < z) :
    IntegrableOn (sectionKernel y z) (Ioo y z) ∧
      (∫ r in Ioo y z, sectionKernel y z r) = Real.pi := by
  let d : ℝ := z - y
  have hd : 0 < d := sub_pos.mpr hyz
  have htrans (r : ℝ) (hr : r ∈ Ioo y z) :
      sectionKernel y z r = d⁻¹ * arcsineKernel ((r - y) / d) := by
    have e₁ : r - y = d * ((r - y) / d) := by field_simp
    have e₂ : z - r = d * (1 - (r - y) / d) := by dsimp [d]; field_simp; ring
    have hs₁ := (congrArg Real.sqrt e₁).trans (Real.sqrt_mul hd.le _)
    have hs₂ := (congrArg Real.sqrt e₂).trans (Real.sqrt_mul hd.le _)
    unfold sectionKernel arcsineKernel
    rw [hs₁, hs₂]
    rw [show (Real.sqrt d * Real.sqrt ((r - y) / d)) *
        (Real.sqrt d * Real.sqrt (1 - (r - y) / d)) =
        (Real.sqrt d * Real.sqrt d) *
          (Real.sqrt ((r - y) / d) * Real.sqrt (1 - (r - y) / d)) by ring,
      ← pow_two, Real.sq_sqrt hd.le, mul_inv]
  have hcomp : IntervalIntegrable (fun r => arcsineKernel ((r - y) / d)) volume y z := by
    have h := (arcsineKernel_normalized.1.comp_mul_right (c := d⁻¹)).comp_add_right (-y)
    simpa [d, div_eq_mul_inv, sub_eq_add_neg] using h
  have hcongr : (fun r => sectionKernel y z r) =ᵐ[volume.restrict (Ioo y z)]
      (fun r => d⁻¹ * arcsineKernel ((r - y) / d)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact htrans r hr
  constructor
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hyz.le).mp
      (hcomp.const_mul d⁻¹)).congr hcongr.symm
  · rw [integral_congr_ae hcongr, integral_const_mul]
    have hintegral : (∫ r in Ioo y z, arcsineKernel ((r - y) / d)) =
        d * Real.pi := by
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hyz.le]
      have haffine (r : ℝ) : (r - y) / d = d⁻¹ * r - d⁻¹ * y := by
        simp only [div_eq_inv_mul, mul_sub]
      simp_rw [haffine]
      rw [intervalIntegral.integral_comp_mul_sub _ (inv_ne_zero hd.ne')]
      have hendpoint : (z - y) * d⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
      rw [inv_inv, ← mul_sub, ← mul_sub, sub_self, mul_zero,
        mul_comm d⁻¹ (z - y), hendpoint, arcsineKernel_normalized.2, smul_eq_mul]
    rw [hintegral]
    field_simp

/-- The unnormalized Abel integral from zero to the observation depth. -/
noncomputable def transform (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ y in Ioo 0 r, g y / Real.sqrt (r - y)

private theorem transform_transform_of_measurable {g : ℝ → ℝ} {z : ℝ}
    (hg : Measurable g) (hi : IntegrableOn g (Ioo 0 z)) :
    (∀ᵐ r ∂volume.restrict (Ioo 0 z),
      IntegrableOn (fun y => g y / Real.sqrt (r - y)) (Ioo 0 r)) ∧
    transform (transform g) z = Real.pi * ∫ y in Ioo 0 z, g y := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 z)
  let K : ℝ × ℝ → ℝ :=
    {p | p.2 < p.1}.indicator (fun p => g p.2 * sectionKernel p.2 z p.1)
  have hm : Measurable K := by
    apply Measurable.indicator
    · unfold sectionKernel
      fun_prop
    · exact measurableSet_lt measurable_snd measurable_fst
  have hmass (y : ℝ) (hy : y ∈ Ioo 0 z) :
      Integrable (fun r => K (r, y)) μ ∧
        (∫ r, K (r, y) ∂μ) = g y * Real.pi := by
    have hslice : (fun r => K (r, y)) =
        (Ioi y).indicator (fun r => g y * sectionKernel y z r) := rfl
    have hrestrict : μ.restrict (Ioi y) = volume.restrict (Ioo y z) := by
      dsimp [μ]
      rw [Measure.restrict_restrict measurableSet_Ioi]
      congr 1
      ext r
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans h.1, h.2⟩⟩
    rw [hslice, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi]
    unfold IntegrableOn
    rw [hrestrict]
    exact ⟨(sectionKernel_normalized hy.2).1.const_mul (g y),
      by rw [integral_const_mul, (sectionKernel_normalized hy.2).2]⟩
  have hae : ∀ᵐ y ∂μ, y ∈ Ioo 0 z := ae_restrict_mem measurableSet_Ioo
  have hnorm (p : ℝ × ℝ) :
      ‖K p‖ = {q | q.2 < q.1}.indicator
        (fun q => |g q.2| * sectionKernel q.2 z q.1) p := by
    by_cases hp : p.2 < p.1
    · have hpos : 0 ≤ sectionKernel p.2 z p.1 := by unfold sectionKernel; positivity
      simp [K, hp, Real.norm_eq_abs, abs_of_nonneg hpos]
    · simp [K, hp]
  have hiK : Integrable K (μ.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨hae.mono fun y hy =>
      (hmass y hy).1, ?_⟩
    apply (hi.abs.mul_const Real.pi).congr
    filter_upwards [hae] with y hy
    have hr : μ.restrict (Ioi y) = volume.restrict (Ioo y z) := by
      dsimp [μ]
      rw [Measure.restrict_restrict measurableSet_Ioi]
      congr 1
      ext r
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans h.1, h.2⟩⟩
    simp_rw [hnorm]
    change |g y| * Real.pi = ∫ r, (Ioi y).indicator
      (fun r => |g y| * sectionKernel y z r) r ∂μ
    rw [integral_indicator measurableSet_Ioi, hr, integral_const_mul,
      (sectionKernel_normalized hy.2).2]
  have hslice (r : ℝ) : (fun y => K (r, y)) =
      (Iio r).indicator (fun y => (g y / Real.sqrt (r - y)) * (Real.sqrt (z - r))⁻¹) := by
    funext y
    by_cases hy : y < r <;>
      simp [K, hy, sectionKernel, div_eq_mul_inv, mul_assoc,
        mul_comm (Real.sqrt (z - r))⁻¹ (Real.sqrt (r - y))⁻¹]
  have hrestrict (r : ℝ) (hr : r ∈ Ioo 0 z) :
      μ.restrict (Iio r) = volume.restrict (Ioo 0 r) := by
    dsimp [μ]
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hr.2⟩⟩
  have hslices : ∀ᵐ r ∂μ, IntegrableOn (fun y => g y / Real.sqrt (r - y)) (Ioo 0 r) := by
    filter_upwards [hae, hiK.prod_right_ae] with r hr hs
    rw [hslice r, integrable_indicator_iff measurableSet_Iio, IntegrableOn, hrestrict r hr] at hs
    have hne : (Real.sqrt (z - r))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.2 (sub_pos.2 hr.2)).ne'
    exact (integrable_mul_const_iff hne.isUnit _).1 hs
  have houter (r : ℝ) (hr : r ∈ Ioo 0 z) :
      (∫ y, K (r, y) ∂μ) = transform g r / Real.sqrt (z - r) := by
    rw [hslice r, integral_indicator measurableSet_Iio, hrestrict r hr, transform, div_eq_mul_inv,
      integral_mul_const]
  refine ⟨hslices, ?_⟩
  calc
    transform (transform g) z = ∫ r, (∫ y, K (r, y) ∂μ) ∂μ := by
      unfold transform
      apply integral_congr_ae
      exact hae.mono fun r hr => (houter r hr).symm
    _ = ∫ y, (∫ r, K (r, y) ∂μ) ∂μ := integral_integral_swap hiK
    _ = Real.pi * ∫ y in Ioo 0 z, g y := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact hae.mono fun y hy => (hmass y hy).2.trans (mul_comm _ _)

private theorem transform_transform_with_slices {g : ℝ → ℝ} {z : ℝ}
    (hi : IntegrableOn g (Ioo 0 z)) :
    (∀ᵐ r ∂volume.restrict (Ioo 0 z),
      IntegrableOn (fun y => g y / Real.sqrt (r - y)) (Ioo 0 r)) ∧
    transform (transform g) z = Real.pi * ∫ y in Ioo 0 z, g y := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 z)
  have hg : AEMeasurable g μ := hi.aestronglyMeasurable.aemeasurable
  have heq := hg.ae_eq_mk
  have hsame (r : ℝ) (hr : r ≤ z) : transform g r = transform (hg.mk g) r := by
    unfold transform
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hr) heq]
      with y hy
    rw [hy]
  have hsame' : transform g =ᵐ[μ] transform (hg.mk g) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    exact hsame r (mem_Ioo.mp hr).2.le
  have hcomp := transform_transform_of_measurable hg.measurable_mk (hi.congr heq)
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, hcomp.1] with r hr hs
    apply hs.congr
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hr.2.le) heq]
      with y hy
    rw [hy]
  · calc
      transform (transform g) z = transform (transform (hg.mk g)) z := by
        change (∫ r in Ioo 0 z, transform g r / Real.sqrt (z - r)) =
          ∫ r in Ioo 0 z, transform (hg.mk g) r / Real.sqrt (z - r)
        apply integral_congr_ae
        filter_upwards [hsame'] with r hr
        rw [hr]
      _ = Real.pi * ∫ y in Ioo 0 z, hg.mk g y :=
        hcomp.2
      _ = Real.pi * ∫ y in Ioo 0 z, g y := by
        rw [integral_congr_ae heq]

/-- Two successive Abel integrations give π times the ordinary integral. -/
theorem transform_transform {g : ℝ → ℝ} {z : ℝ} (hi : IntegrableOn g (Ioo 0 z)) :
    transform (transform g) z = Real.pi * ∫ y in Ioo 0 z, g y :=
  (transform_transform_with_slices hi).2

/-- The loss profile, with sequence index n corresponding to multiplicity n + 1. -/
noncomputable def multiplicityProfile (w : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n, w n * (1 - (1 - y) ^ (n + 1))

private lemma multiplicityProfile_bounds {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (n + 1 : ℝ) * w n))
    {y : ℝ} (hy : y ∈ Icc 0 1) :
    0 ≤ multiplicityProfile w y ∧
      multiplicityProfile w y ≤ y * ∑' n : ℕ, (n + 1 : ℝ) * w n := by
  have hn (n : ℕ) : 0 ≤ w n * (1 - (1 - y) ^ (n + 1)) := by
    apply mul_nonneg (hw n)
    exact sub_nonneg.mpr (pow_le_one₀ (by linarith [hy.2]) (by linarith [hy.1]))
  have hb (n : ℕ) : w n * (1 - (1 - y) ^ (n + 1)) ≤ y * ((n + 1 : ℝ) * w n) := by
    have hBernoulli := one_add_mul_sub_le_pow (a := 1 - y) (by linarith [hy.2] :
      -1 ≤ 1 - y) (n + 1)
    have hp : 1 - (1 - y) ^ (n + 1) ≤ (n + 1 : ℝ) * y := by
      push_cast at hBernoulli
      linarith only [hBernoulli]
    calc
      _ ≤ w n * ((n + 1 : ℝ) * y) := mul_le_mul_of_nonneg_left hp (hw n)
      _ = _ := by ring
  have hs' := hs.mul_left y
  have hterm := Summable.of_nonneg_of_le hn hb hs'
  exact ⟨tsum_nonneg hn, by
    unfold multiplicityProfile
    rw [← tsum_mul_left]
    exact hterm.tsum_le_tsum hb hs'⟩

private theorem multiplicityProfile_transform_transform (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (n + 1 : ℝ) * w n))
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) :
    transform (transform (fun y => multiplicityProfile w y * y ^ (-3 / 2 : ℝ))) z =
      Real.pi * ∫ y in Ioo 0 z, multiplicityProfile w y * y ^ (-3 / 2 : ℝ) := by
  apply transform_transform
  let C : ℝ := ∑' n : ℕ, (n + 1 : ℝ) * w n
  have hpow : IntegrableOn (fun y : ℝ => y ^ (-1 / 2 : ℝ)) (Ioo 0 z) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hz).2 (by norm_num)
  refine (hpow.const_mul C).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ (by fun_prop)
    unfold multiplicityProfile
    exact Measurable.tsum fun n => by fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    obtain ⟨hy₀, hyz⟩ := Set.mem_Ioo.mp hy
    obtain ⟨hn, hb⟩ := multiplicityProfile_bounds hw hs ⟨hy₀.le, hyz.le.trans hz₁⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (Real.rpow_nonneg hy₀.le _))]
    calc
      _ ≤ (y * C) * y ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hy₀.le _)
      _ = C * y ^ (-1 / 2 : ℝ) := by
        rw [mul_comm y C, mul_assoc]
        congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy₀]
        norm_num

private noncomputable def depthSubstitute (r u : ℝ) : ℝ := r / (1 + u ^ 2)

private lemma depthSubstitute_range {r : ℝ} (hr : 0 < r) :
    depthSubstitute r '' Ioi 0 = Ioo 0 r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu₀ : 0 < u := hu
    have hd : 1 < 1 + u ^ 2 := by nlinarith only [sq_pos_of_pos hu₀]
    exact ⟨div_pos hr (by positivity), (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
  · rintro hy
    have hy₀ := hy.1
    have hpos : 0 < r / y - 1 := sub_pos.mpr ((one_lt_div hy₀).2 hy.2)
    refine ⟨Real.sqrt (r / y - 1), Real.sqrt_pos.mpr hpos, ?_⟩
    simp only [depthSubstitute, Real.sq_sqrt hpos.le]
    rw [show 1 + (r / y - 1) = r / y by ring]
    field_simp

private lemma depthSubstitute_inj {r : ℝ} (hr : 0 < r) :
    InjOn (depthSubstitute r) (Ioi 0) := by
  intro u hu v hv heq
  have hu₀ : 0 < u := hu
  have hv₀ : 0 < v := hv
  have heq' : r * (1 + v ^ 2) = r * (1 + u ^ 2) :=
    (div_eq_div_iff (by positivity) (by positivity)).mp heq
  have hs := mul_left_cancel₀ hr.ne' heq'
  have hs' : v ^ 2 = u ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with h | h
  · exact h.symm
  · linarith

private lemma depthSubstitute_deriv (r u : ℝ) :
    HasDerivAt (depthSubstitute r)
      (-(r * (2 * u)) / (1 + u ^ 2) ^ 2) u := by
  have hD : (1 + id u ^ 2) ≠ 0 := by dsimp; positivity
  have h := (hasDerivAt_const u r).div
    (((hasDerivAt_id u).pow 2).const_add 1) hD
  convert h using 1
  · rfl
  · simp [id]

private lemma depthSubstitute_normalize {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    |-(r * (2 * u)) / (1 + u ^ 2) ^ 2| *
        ((depthSubstitute r u) ^ (-3 / 2 : ℝ) /
          Real.sqrt (r - depthSubstitute r u)) = 2 / r := by
  let d := 1 + u ^ 2
  let y := depthSubstitute r u
  have hd : 0 < d := by dsimp [d]; positivity
  have hdy : y = r / d := rfl
  have hd₁ : 1 < d := by dsimp [d]; nlinarith only [sq_pos_of_pos hu]
  have hy : 0 < y := by rw [hdy]; positivity
  have hgap : 0 < r - y := by
    apply sub_pos.mpr
    rw [hdy, div_lt_iff₀ hd]
    nlinarith
  have hprod : Real.sqrt y * Real.sqrt (r - y) = r * u / d := by
    have hsq : (Real.sqrt y * Real.sqrt (r - y)) ^ 2 = (r * u / d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hy.le, Real.sq_sqrt hgap.le, hdy]
      field_simp
      dsimp [d]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hh | hh
    · exact hh
    · have hl : 0 ≤ Real.sqrt y * Real.sqrt (r - y) := by positivity
      have hp : 0 < r * u / d := by positivity
      linarith
  have hpow : y ^ (-3 / 2 : ℝ) = (y * Real.sqrt y)⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hy.le,
      Real.rpow_add hy, Real.rpow_one, ← Real.sqrt_eq_rpow]
  change |-(r * (2 * u)) / d ^ 2| * (y ^ (-3 / 2 : ℝ) / Real.sqrt (r - y)) = _
  have habs : |-(r * (2 * u)) / d ^ 2| = (r * (2 * u)) / d ^ 2 := by
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  rw [habs, hpow, div_eq_mul_inv ((y * Real.sqrt y)⁻¹), ← mul_inv, mul_assoc y, hprod, hdy]
  field_simp

private theorem transform_eq_profile_integral (F : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    transform (fun y => F y * y ^ (-3 / 2 : ℝ)) r =
      (∫ u : ℝ, F (depthSubstitute r u)) / r := by
  have hc := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := depthSubstitute r)
    (f' := fun u => -(r * (2 * u)) / (1 + u ^ 2) ^ 2)
    measurableSet_Ioi
    (fun u _ => (depthSubstitute_deriv r u).hasDerivWithinAt)
    (depthSubstitute_inj hr)
    (fun y => F y * y ^ (-3 / 2 : ℝ) / Real.sqrt (r - y))
  rw [depthSubstitute_range hr] at hc
  unfold transform
  rw [hc]
  have heven : (∫ u : ℝ, F (depthSubstitute r u)) =
      2 * ∫ u in Ioi (0 : ℝ), F (depthSubstitute r u) := by
    simpa only [depthSubstitute, sq_abs]
      using (integral_comp_abs (f := fun u => F (depthSubstitute r u)))
  rw [heven, show 2 * (∫ u in Ioi (0 : ℝ), F (depthSubstitute r u)) / r =
    (2 / r) * ∫ u in Ioi (0 : ℝ), F (depthSubstitute r u) by ring, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [smul_eq_mul]
  calc
    _ = (|-(r * (2 * u)) / (1 + u ^ 2) ^ 2| *
          ((depthSubstitute r u) ^ (-3 / 2 : ℝ) / Real.sqrt (r - depthSubstitute r u))) *
        F (depthSubstitute r u) := by ring
    _ = _ := by rw [depthSubstitute_normalize hr hu]

/-- The Poisson deficit profile supplies the first Abel integral of the weighted input. -/
theorem profile_integral_abel_composition (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (n + 1 : ℝ) * w n))
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) :
    (∫ r in Ioo 0 z, ((∫ u : ℝ, multiplicityProfile w (r / (1 + u ^ 2))) / r) /
      Real.sqrt (z - r)) =
      Real.pi * ∫ y in Ioo 0 z, multiplicityProfile w y * y ^ (-3 / 2 : ℝ) := by
  calc
    _ = transform (transform (fun y => multiplicityProfile w y * y ^ (-3 / 2 : ℝ))) z := by
      change _ = ∫ r in Ioo 0 z,
        transform (fun y => multiplicityProfile w y * y ^ (-3 / 2 : ℝ)) r / Real.sqrt (z - r)
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change ((∫ u, multiplicityProfile w (depthSubstitute r u)) / r) / _ =
        transform (fun y => multiplicityProfile w y * y ^ (-3 / 2 : ℝ)) r / _
      rw [transform_eq_profile_integral (multiplicityProfile w) hr.1]
    _ = _ := multiplicityProfile_transform_transform w hw hs hz hz₁

end D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition
