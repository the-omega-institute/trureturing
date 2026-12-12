/- GID: D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Total variation of the squared Carleman multiplier across all real frequencies. -/

import D5.S3.Quantum.Analysis.Hankel.CarlemanFourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Monotonicity and total variation of the squared Carleman multiplier. -/

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace D5.S3.Quantum.Analysis.Hankel

set_option autoImplicit false

private theorem spectrum_even (x : ℝ) : carlemanSpectrum (-x) = carlemanSpectrum x := by
  simp only [carlemanSpectrum, mul_neg, cosh_neg]

private theorem carlemanSpectrum_antitone : AntitoneOn carlemanSpectrum (Ici 0) := by
  intro x hx y hy hxy
  have hpos (t : ℝ) (ht : t ∈ Ici 0) : 0 ≤ π*t := mul_nonneg pi_pos.le ht
  have hcosh : cosh (π*x) ≤ cosh (π*y) := by
    rw [cosh_le_cosh, abs_of_nonneg (hpos x hx), abs_of_nonneg (hpos y hy)]
    exact mul_le_mul_of_nonneg_left hxy pi_pos.le
  unfold carlemanSpectrum
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cosh_pos _).le hcosh 2) (by norm_num)

private theorem carlemanSpectrum_monotone : MonotoneOn carlemanSpectrum (Iic 0) := by
  intro x hx y hy hxy
  rw [← spectrum_even x, ← spectrum_even y]
  exact carlemanSpectrum_antitone (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hy)))
    (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hx))) (neg_le_neg hxy)

private theorem spectrum_pos (x : ℝ) : 0 < carlemanSpectrum x := by
  unfold carlemanSpectrum
  positivity

private theorem spectrum_le_quarter (x : ℝ) : carlemanSpectrum x ≤ 1/4 := by
  have hzero : carlemanSpectrum 0 = 1/4 := by norm_num [carlemanSpectrum]
  rw [← hzero]
  rcases le_total x 0 with hx | hx
  · exact carlemanSpectrum_monotone (mem_Iic.mpr hx) (mem_Iic.mpr le_rfl) hx
  · exact carlemanSpectrum_antitone (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

private theorem variation_le_of_monotone_range {f : ℝ → ℝ} {s : Set ℝ}
    (hm : MonotoneOn f s) {lo hi : ℝ} (hlo : ∀ x ∈ s, lo ≤ f x)
    (hhi : ∀ x ∈ s, f x ≤ hi) : eVariationOn f s ≤ ENNReal.ofReal (hi-lo) := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  simp only [mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
  intro a b as bs hab
  rw [hm.eVariationOn_eq as bs]
  exact ENNReal.ofReal_mono (sub_le_sub (hhi b bs) (hlo a as))

private theorem variation_neg (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -f x) s = eVariationOn f s := by
  simp [eVariationOn, edist_dist, Real.dist_eq, abs_sub_comm]

private theorem spectrum_variation_univ_le :
    eVariationOn carlemanSpectrum univ ≤ ENNReal.ofReal (1/2) := by
  have hL : eVariationOn carlemanSpectrum (Iic 0) ≤ ENNReal.ofReal (1/4) := by
    simpa only [sub_zero] using variation_le_of_monotone_range carlemanSpectrum_monotone
      (lo := 0) (hi := 1/4) (fun x _ => (spectrum_pos x).le) (fun x _ => spectrum_le_quarter x)
  have hR : eVariationOn carlemanSpectrum (Ici 0) ≤ ENNReal.ofReal (1/4) := by
    rw [← variation_neg]
    have hm : MonotoneOn (fun x => -carlemanSpectrum x) (Ici 0) :=
      fun x hx y hy hxy => neg_le_neg (carlemanSpectrum_antitone hx hy hxy)
    have h := variation_le_of_monotone_range hm (lo := -(1/4)) (hi := 0)
      (fun x _ => neg_le_neg (spectrum_le_quarter x))
      (fun x _ => neg_nonpos.mpr (spectrum_pos x).le)
    simpa only [sub_neg_eq_add, zero_add] using h
  have hjoin := eVariationOn.union carlemanSpectrum
    (s := Iic 0) (t := Ici 0) (x := 0)
    ⟨mem_Iic.mpr le_rfl, fun _ h => mem_Iic.mp h⟩ ⟨mem_Ici.mpr le_rfl, fun _ h => mem_Ici.mp h⟩
  rw [Iic_union_Ici_of_le (le_refl _)] at hjoin
  rw [hjoin]
  refine (add_le_add hL hR).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The squared Carleman multiplier has variation at most one half on any set
of real frequencies, including the whole frequency axis. -/
private theorem carlemanSpectrum_variation_le (s : Set ℝ) :
    eVariationOn carlemanSpectrum s ≤ ENNReal.ofReal (1/2) :=
  (eVariationOn.mono carlemanSpectrum (subset_univ s)).trans spectrum_variation_univ_le

private theorem carlemanSpectrum_tendsto_zero : Tendsto carlemanSpectrum atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => exp (π * x) / 2) atTop atTop :=
    ((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop pi_pos)).atTop_div_const
      (by norm_num))
  have hc : Tendsto (fun x : ℝ => cosh (π * x)) atTop atTop :=
    tendsto_atTop_mono (fun x => by rw [cosh_eq]; linarith [exp_pos (-(π*x))]) h
  have hd : Tendsto (fun x : ℝ => 4 * cosh (π * x)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hc).const_mul_atTop (by norm_num)
  change Tendsto (fun x : ℝ => 1 / (4 * cosh (π * x)^2)) atTop (𝓝 0)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hd

private theorem carlemanSpectrum_variation_univ :
    eVariationOn carlemanSpectrum univ = ENNReal.ofReal (1/2) := by
  refine le_antisymm (carlemanSpectrum_variation_le _) ?_
  have hvar (x : ℝ) (hx : 0 ≤ x) :
      ENNReal.ofReal (1/4 - carlemanSpectrum x) +
        ENNReal.ofReal (1/4 - carlemanSpectrum x) ≤ eVariationOn carlemanSpectrum univ := by
    have he : edist (carlemanSpectrum 0) (carlemanSpectrum x) =
        ENNReal.ofReal (1/4 - carlemanSpectrum x) := by
      rw [edist_dist, Real.dist_eq, abs_of_nonneg]
      · norm_num [carlemanSpectrum]
      · have h0 : carlemanSpectrum 0 = 1/4 := by norm_num [carlemanSpectrum]
        rw [h0]
        exact sub_nonneg.mpr (spectrum_le_quarter x)
    have hL := eVariationOn.edist_le carlemanSpectrum
      (s := Iic 0) (x := 0) (y := -x) (mem_Iic.mpr le_rfl) (mem_Iic.mpr (neg_nonpos.mpr hx))
    have hR := eVariationOn.edist_le carlemanSpectrum
      (s := Ici 0) (x := 0) (y := x) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx)
    rw [spectrum_even, he] at hL
    rw [he] at hR
    have hj := eVariationOn.add_le_union carlemanSpectrum
      (s := Iic 0) (t := Ici 0)
      (fun _ ha _ hb => (mem_Iic.mp ha).trans (mem_Ici.mp hb))
    rw [Iic_union_Ici_of_le (le_refl _)] at hj
    exact (add_le_add hL hR).trans hj
  have hlim : Tendsto (fun x : ℝ => ENNReal.ofReal (1/4 - carlemanSpectrum x))
      atTop (𝓝 (ENNReal.ofReal (1/4))) := by
    simpa only [sub_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub carlemanSpectrum_tendsto_zero)
  have hl := le_of_tendsto (hlim.add hlim) ((eventually_ge_atTop (0 : ℝ)).mono hvar)
  rwa [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1/4 : ℝ) + 1/4 = 1/2 by norm_num] at hl

private theorem carlemanSpectrum_hasDerivAt (x : ℝ) : HasDerivAt carlemanSpectrum
    (-(π * sinh (π*x)) / (2 * cosh (π*x)^3)) x := by
  have hc := (Real.hasDerivAt_cosh (π*x)).comp x ((hasDerivAt_id x).const_mul π)
  have h := (hasDerivAt_const x (1 : ℝ)).div ((hc.pow 2).const_mul 4)
    (show 4 * cosh (π*x)^2 ≠ 0 by positivity)
  convert h using 1
  · rfl
  · simp only [Function.comp_def, Pi.pow_apply, mul_one]
    norm_num
    field_simp [(cosh_pos (π*x)).ne']
    ring

private theorem carlemanSpectrum_abs_deriv_integral :
    (∫ x : ℝ, |deriv carlemanSpectrum x|) = 1/2 := by
  let q := fun x : ℝ => |deriv carlemanSpectrum x|
  have hneg (x : ℝ) (hx : x ∈ Ioi 0) : deriv carlemanSpectrum x ≤ 0 := by
    rw [(carlemanSpectrum_hasDerivAt x).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg pi_pos.le (sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le hx.le))))
      (by positivity)
  have habs : EqOn q (fun x => -(deriv carlemanSpectrum x)) (Ioi 0) :=
    fun x hx => abs_of_nonpos (hneg x hx)
  have h_even (x : ℝ) : q (-x) = q x := by
    simp only [q, (carlemanSpectrum_hasDerivAt _).deriv, mul_neg, cosh_neg, sinh_neg,
      abs_div, abs_neg]
  have hderiv (x : ℝ) (_ : x ∈ Ici 0) :
      HasDerivAt carlemanSpectrum (deriv carlemanSpectrum x) x :=
    (carlemanSpectrum_hasDerivAt x).differentiableAt.hasDerivAt
  have hi : IntegrableOn q (Ioi 0) := (integrableOn_congr_fun habs measurableSet_Ioi).mpr
    (integrableOn_Ioi_deriv_of_nonpos' hderiv hneg carlemanSpectrum_tendsto_zero).neg
  have hr : (∫ x in Ioi 0, q x) = 1/4 := by
    rw [setIntegral_congr_fun measurableSet_Ioi habs, integral_neg,
      integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hneg carlemanSpectrum_tendsto_zero]
    norm_num [carlemanSpectrum]
  have hp : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
  have he : q ∘ (fun x : ℝ => -x) = q := funext h_even
  have hj : IntegrableOn (q ∘ (fun x : ℝ => -x)) ((fun x : ℝ => -x) ⁻¹' Ioi 0) ↔
      IntegrableOn q (Ioi 0) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding
  have hj' : IntegrableOn q (Iio 0) := by simpa only [hp, he] using hj.mpr hi
  have hl : (∫ x in Iio 0, q x) = 1/4 := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding q (Ioi 0)
    change (∫ x in (fun x : ℝ => -x) ⁻¹' Ioi 0, (q ∘ (fun x : ℝ => -x)) x) =
      (∫ x in Ioi 0, q x) at h
    rw [hp, he] at h
    exact h.trans hr
  have hj'' : IntegrableOn q (Iic 0) := by rwa [integrableOn_Iic_iff_integrableOn_Iio]
  have hall : Integrable q := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hj'', hi⟩
  change (∫ x, q x) = _
  rw [← integral_add_compl measurableSet_Ioi hall, compl_Ioi, integral_Iic_eq_integral_Iio,
    hr, hl]
  norm_num

/-- The multiplier has variation at most one half on any set of frequencies.
On the full real line the bound is attained and agrees with the absolute derivative integral. -/
theorem carlemanSpectrum_variation (s : Set ℝ) :
    eVariationOn carlemanSpectrum s ≤ ENNReal.ofReal (1 / 2) ∧
      (s = univ → eVariationOn carlemanSpectrum s =
        ENNReal.ofReal (∫ x : ℝ, |deriv carlemanSpectrum x|)) ∧
      (∫ x : ℝ, |deriv carlemanSpectrum x|) = 1 / 2 := by
  refine ⟨carlemanSpectrum_variation_le s, ?_, carlemanSpectrum_abs_deriv_integral⟩
  rintro rfl
  rw [carlemanSpectrum_variation_univ, carlemanSpectrum_abs_deriv_integral]

end D5.S3.Quantum.Analysis.Hankel
