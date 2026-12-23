/- GID: D5/S3/Weil/ZetaTail/PositiveOrdinateStrictMass
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/PositiveOrdinateStrictMass
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Strict positive-ordinate probability tails have a two-term expansion. -/

import D5.S3.Weil.ZetaTail.PositiveOrdinateLaw

namespace D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (count_on_window referenceLaw)
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData (zetaZeroData)
open D5.S3.Weil.ZetaAnalytic.RiemannPoissonDensity (zeroCountingMeasure)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)
open scoped ENNReal Topology

private theorem strict_tail_layer {ν ρ : Measure ℝ} [SFinite ν] [SFinite ρ]
    (G : ℝ) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ u in Ioi G, ∫⁻ t in Ici u, k t ∂ρ ∂ν) =
      ∫⁻ t, k t * ν (Ioc G t) ∂ρ := by
  let f := fun (u t : ℝ) => (Ici u).indicator k t
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then k p.2 else 0)
    exact (hk.comp measurable_snd).ite
      (measurableSet_le measurable_fst measurable_snd) measurable_const
  calc
    (∫⁻ u in Ioi G, ∫⁻ t in Ici u, k t ∂ρ ∂ν) =
        ∫⁻ u in Ioi G, ∫⁻ t, f u t ∂ρ ∂ν := by
      apply lintegral_congr
      intro u
      exact (lintegral_indicator measurableSet_Ici k).symm
    _ = ∫⁻ t, ∫⁻ u in Ioi G, f u t ∂ν ∂ρ :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ t, k t * ν (Ioc G t) ∂ρ := by
      apply lintegral_congr
      intro t
      have heq : (fun u => f u t) = (Iic t).indicator (fun _ => k t) := by
        funext u
        rfl
      rw [heq, lintegral_indicator_const measurableSet_Iic,
        Measure.restrict_apply measurableSet_Iic, inter_comm]
      rfl

private theorem inverse_cube_integral {G : ℝ} (hG : 0 < G) :
    IntegrableOn (fun t : ℝ => 2 / t ^ 3) (Ioi G) ∧
      (∫ t in Ioi G, 2 / t ^ 3) = 1 / G ^ 2 := by
  have hpow : (-3 : ℝ) < -1 := by norm_num
  have hkernel (t : ℝ) (ht : t ∈ Ioi G) :
      2 / t ^ 3 = 2 * t ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
      Real.rpow_neg (hG.trans ht).le, Real.rpow_ofNat, div_eq_mul_inv]
  have hInt : IntegrableOn (fun t : ℝ => 2 * t ^ (-3 : ℝ)) (Ioi G) :=
    (integrableOn_Ioi_rpow_of_lt hpow hG).const_mul 2
  refine ⟨hInt.congr_fun (fun t ht => (hkernel t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hkernel, integral_const_mul,
    integral_Ioi_rpow_of_lt hpow hG,
    show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num,
    Real.rpow_neg hG.le, Real.rpow_ofNat]
  ring

private theorem inverse_square_layer {G : ℝ} (hG : 0 < G) :
    (∫⁻ t in Ici G, ENNReal.ofReal (2 / t ^ 3)) = ENNReal.ofReal (1 / G ^ 2) := by
  obtain ⟨hI, hval⟩ := inverse_cube_integral hG
  rw [← restrict_Ioi_eq_restrict_Ici, ← ofReal_integral_eq_lintegral_ofReal hI]
  · rw [hval]
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := G))] with t ht
    have : 0 < t := hG.trans ht
    positivity

private theorem log_shift_integral {G b : ℝ} (hG : 0 < G)
    (hb : b ≤ Real.log G) :
    IntegrableOn (fun t : ℝ => 2 * (Real.log t - b) / t ^ 2) (Ioi G) ∧
      (∫ t in Ioi G, 2 * (Real.log t - b) / t ^ 2) =
        2 * (Real.log G - b + 1) / G := by
  let F := fun t : ℝ => -(2 * (Real.log t - b + 1) / t)
  have hF (t : ℝ) (ht : G ≤ t) :
      HasDerivAt F (2 * (Real.log t - b) / t ^ 2) t := by
    have ht0 := (hG.trans_le ht).ne'
    have hnum := (((Real.hasDerivAt_log ht0).sub_const b).add_const 1).const_mul 2
    convert ((hnum.div (hasDerivAt_id t) ht0).neg) using 1 <;> try rfl
    simp only [id_eq]
    field_simp [ht0]
    ring
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hi : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := ((hlog.add (hi.const_mul (1 - b))).const_mul (2 : ℝ)).neg
    have hEq : F = fun t => -(2 * (Real.log t / t + (1 - b) * (1 / t))) := by
      funext t
      dsimp [F]
      ring
    simpa [hEq] using h
  have hnonneg : ∀ t ∈ Ioi G, 0 ≤ 2 * (Real.log t - b) / t ^ 2 := by
    intro t ht
    have h := hb.trans (Real.log_le_log hG ht.le)
    positivity
  have hI := integrableOn_Ioi_deriv_of_nonneg' hF hnonneg hlim
  refine ⟨hI, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF hI hlim]
  simp [F]

private theorem log_squared_integral {G : ℝ} (hG : 0 < G) :
    IntegrableOn (fun t : ℝ => 2 * Real.log t ^ 2 / t ^ 3) (Ioi G) ∧
      (∫ t in Ioi G, 2 * Real.log t ^ 2 / t ^ 3) =
        (Real.log G ^ 2 + Real.log G + 1 / 2) / G ^ 2 := by
  let F := fun t : ℝ => -((Real.log t ^ 2 + Real.log t + 1 / 2) / t ^ 2)
  have hF (t : ℝ) (ht : G ≤ t) :
      HasDerivAt F (2 * Real.log t ^ 2 / t ^ 3) t := by
    have ht0 := (hG.trans_le ht).ne'
    have hl := Real.hasDerivAt_log ht0
    have hnum := (((hl.pow 2).add hl).add_const (1 / 2 : ℝ))
    convert ((hnum.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)).neg) using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    field_simp [ht0]
    ring
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlogs : Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hi : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := (((hlogs.add hlog).add (hi.const_mul (1 / 2 : ℝ))).mul hi).neg
    have hEq : F = fun t =>
        -((Real.log t ^ 2 / t + Real.log t / t + (1 / 2 : ℝ) * (1 / t)) * (1 / t)) := by
      funext t
      dsimp [F]
      ring
    simpa [hEq] using h
  have hnonneg : ∀ t ∈ Ioi G, 0 ≤ 2 * Real.log t ^ 2 / t ^ 3 := by
    intro t ht
    have : 0 < t := hG.trans ht
    positivity
  have hI := integrableOn_Ioi_deriv_of_nonneg' hF hnonneg hlim
  refine ⟨hI, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF hI hlim]
  simp [F]

private theorem weighted_count_integral {ν : Measure ℝ} [SFinite ν] {G : ℝ}
    (hG : 0 < G) (hfinite : ∀ t, ν (Ioc G t) ≠ ∞) :
    (∫⁻ t in Ioi G, ENNReal.ofReal (1 / t ^ 2) ∂ν) =
      ∫⁻ t in Ioi G, ENNReal.ofReal ((2 / t ^ 3) * ν.real (Ioc G t)) := by
  calc
    (∫⁻ t in Ioi G, ENNReal.ofReal (1 / t ^ 2) ∂ν) =
        ∫⁻ t in Ioi G, ∫⁻ x in Ici t, ENNReal.ofReal (2 / x ^ 3) ∂volume ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := G))] with t ht
      exact (inverse_square_layer (hG.trans ht)).symm
    _ = ∫⁻ t, ENNReal.ofReal (2 / t ^ 3) * ν (Ioc G t) :=
      strict_tail_layer G (by fun_prop)
    _ = ∫⁻ t in Ioi G, ENNReal.ofReal ((2 / t ^ 3) * ν.real (Ioc G t)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro t
      by_cases ht : G < t
      · have ht0 := hG.trans ht
        rw [indicator_of_mem (show t ∈ Ioi G from ht), ENNReal.ofReal_mul (by positivity),
          ofReal_measureReal (hfinite t)]
      · have hempty : Ioc G t = ∅ := Ioc_eq_empty_of_le (le_of_not_gt ht)
        rw [indicator_of_notMem (show t ∉ Ioi G from ht), hempty, measure_empty, mul_zero]

private theorem reciprocal_tail_count_error {ν : Measure ℝ} [SFinite ν]
    {G b c D : ℝ} (hG : 0 < G) (hlog : 1 ≤ Real.log G)
    (hb : b + 1 ≤ Real.log G) (hD : 0 ≤ D)
    (hfinite : ∀ t, ν (Ioc G t) ≠ ∞)
    (hcount : ∀ t, G < t →
      |ν.real (Ioc G t) - c * (t * (Real.log t - (b + 1)) -
          G * (Real.log G - (b + 1)))| ≤ D * (Real.log t ^ 2 + Real.log G ^ 2)) :
    IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi G) ν ∧
    |(∫ t in Ioi G, 1 / t ^ 2 ∂ν) - c * (Real.log G - b + 1) / G| ≤
      4 * D * (Real.log G ^ 2 / G ^ 2) := by
  let w : ℝ → ℝ := fun t => 2 / t ^ 3
  let main : ℝ → ℝ := fun t => c * (2 * (Real.log t - (b + 1)) / t ^ 2) -
    c * (G * (Real.log G - (b + 1))) * w t
  let f : ℝ → ℝ := fun t => w t * ν.real (Ioc G t)
  let bound : ℝ → ℝ := fun t => D * (2 * Real.log t ^ 2 / t ^ 3 + Real.log G ^ 2 * w t)
  obtain ⟨hw, hwval⟩ := inverse_cube_integral hG
  obtain ⟨hmain, hmainval⟩ := log_shift_integral hG hb
  obtain ⟨hquad, hquadval⟩ := log_squared_integral hG
  have hmi : IntegrableOn main (Ioi G) := by
    exact (hmain.const_mul c).sub (hw.const_mul (c * (G * (Real.log G - (b + 1)))))
  have hbi : IntegrableOn bound (Ioi G) := by
    exact (hquad.add (hw.const_mul (Real.log G ^ 2))).const_mul D
  have hmCount : Monotone (fun t => ν (Ioc G t)) := by
    intro x y hxy
    exact measure_mono (Ioc_subset_Ioc_right hxy)
  have hfm : Measurable f :=
    (show Measurable w by unfold w; fun_prop).mul
      (ENNReal.measurable_toReal.comp hmCount.measurable)
  have hmainm : Measurable main := by unfold main w; fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Ioi G) : |f t - main t| ≤ bound t := by
    have ht0 := hG.trans (mem_Ioi.mp ht)
    have hw0 : 0 ≤ w t := by unfold w; positivity
    have heq : f t - main t =
        w t * (ν.real (Ioc G t) -
          c * (t * (Real.log t - (b + 1)) - G * (Real.log G - (b + 1)))) := by
      dsimp [f, main, w]
      field_simp [ht0.ne']
    rw [heq, abs_mul, abs_of_nonneg hw0]
    calc
      _ ≤ w t * (D * (Real.log t ^ 2 + Real.log G ^ 2)) :=
        mul_le_mul_of_nonneg_left (hcount t ht) hw0
      _ = bound t := by dsimp [bound, w]; ring
  have hdiff : IntegrableOn (fun t => f t - main t) (Ioi G) :=
    hbi.mono' (hfm.sub hmainm).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := G))] with t ht
      simpa only [Real.norm_eq_abs] using hpoint t ht)
  have hfi : IntegrableOn f (Ioi G) := by
    apply (hdiff.add hmi).congr
    exact ae_of_all _ fun t => sub_add_cancel (f t) (main t)
  have hfnn : 0 ≤ᵐ[volume.restrict (Ioi G)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := G))] with t ht
    have : 0 < t := hG.trans ht
    dsimp [f, w]
    exact mul_nonneg (by positivity) measureReal_nonneg
  have htm : Measurable (fun t : ℝ => 1 / t ^ 2) := by fun_prop
  have htnn : 0 ≤ᵐ[ν.restrict (Ioi G)] (fun t : ℝ => 1 / t ^ 2) :=
    ae_of_all _ fun _ => by positivity
  have hEq := weighted_count_integral hG hfinite
  have hTI : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi G) ν := by
    refine ⟨htm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal htnn, hEq, ← ofReal_integral_eq_lintegral_ofReal hfi hfnn]
    exact ENNReal.ofReal_lt_top
  have hval : (∫ t in Ioi G, 1 / t ^ 2 ∂ν) = ∫ t in Ioi G, f t := by
    rw [integral_eq_lintegral_of_nonneg_ae htnn htm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hfnn hfm.aestronglyMeasurable, hEq]
  have hmval : (∫ t in Ioi G, main t) = c * (Real.log G - b + 1) / G := by
    unfold main
    rw [integral_sub (hmain.const_mul c) (hw.const_mul _),
      integral_const_mul, integral_const_mul, hmainval, hwval]
    field_simp [hG.ne']
    ring
  refine ⟨hTI, ?_⟩
  rw [hval, ← hmval, ← integral_sub hfi hmi]
  calc
    _ ≤ ∫ t in Ioi G, |f t - main t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioi G, bound t := by
      apply integral_mono_ae hdiff.abs hbi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := G))] with t ht
      exact hpoint t ht
    _ = D * ((Real.log G ^ 2 + Real.log G + 1 / 2) / G ^ 2 +
        Real.log G ^ 2 * (1 / G ^ 2)) := by
      unfold bound
      rw [integral_const_mul, integral_add hquad (hw.const_mul _), integral_const_mul,
        hquadval, hwval]
    _ ≤ 4 * D * (Real.log G ^ 2 / G ^ 2) := by
      have hG2 : 0 < G ^ 2 := by positivity
      calc
        _ = D * ((2 * Real.log G ^ 2 + Real.log G + 1 / 2) / G ^ 2) := by ring
        _ ≤ D * ((4 * Real.log G ^ 2) / G ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hD
          apply div_le_div_of_nonneg_right _ hG2.le
          nlinarith [sq_nonneg (Real.log G - 1)]
        _ = _ := by ring

private theorem corrected_reciprocal_error {ν : Measure ℝ} {G : ℝ}
    (hG : 0 < G) (hI : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi G) ν) :
    IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + 1 / 4)) (Ioi G) ν ∧
      |(∫ t in Ioi G, 1 / (t ^ 2 + 1 / 4) ∂ν) -
        ∫ t in Ioi G, 1 / t ^ 2 ∂ν| ≤
      1 / (4 * G ^ 2) * ∫ t in Ioi G, 1 / t ^ 2 ∂ν := by
  let f : ℝ → ℝ := fun t => 1 / t ^ 2
  let g : ℝ → ℝ := fun t => 1 / (t ^ 2 + 1 / 4)
  let c : ℝ := 1 / (4 * G ^ 2)
  have hpoint (t : ℝ) (ht : t ∈ Ioi G) : |g t - f t| ≤ c * f t := by
    have ht0 := hG.trans ht
    have ht2 : 0 < t ^ 2 := by positivity
    have hden : 0 < t ^ 2 + 1 / 4 := by positivity
    have hdiff : g t - f t = -((1 / 4) / (t ^ 2 + 1 / 4) * f t) := by
      dsimp [g, f]
      field_simp [ht2.ne', hden.ne']
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (by dsimp [f]; positivity)]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [f]; positivity)
    dsimp [c]
    have hsq := pow_le_pow_left₀ hG.le (mem_Ioi.mp ht).le 2
    rw [show (1 / 4 : ℝ) / (t ^ 2 + 1 / 4) = 1 / (4 * (t ^ 2 + 1 / 4)) by
      field_simp [hden.ne'] ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hbig : IntegrableOn (fun t => c * f t) (Ioi G) ν := hI.const_mul c
  have hm : Measurable (fun t => g t - f t) := by unfold f g; fun_prop
  have hdiff : IntegrableOn (fun t => g t - f t) (Ioi G) ν :=
    hbig.mono' hm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := G))] with t ht
      simpa only [Real.norm_eq_abs] using hpoint t ht)
  have hg : IntegrableOn g (Ioi G) ν := (hdiff.add hI).congr
    (ae_of_all _ fun t => sub_add_cancel (g t) (f t))
  refine ⟨hg, ?_⟩
  rw [← integral_sub hg hI, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hdiff.abs hbig (by
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := G))] with t ht
    exact hpoint t ht))

/-- The corrected positive-ordinate law has a two-term probability tail at a
strict cutoff, including cutoffs that are zero ordinates. -/
theorem referenceLaw_strictMass_twoTerms :
    ∃ G₀ C : ℝ, 1 < G₀ ∧ 0 ≤ C ∧ ∀ G, G₀ ≤ G →
      |referenceLaw.real (Ioi G) -
        (Real.log (G / (2 * Real.pi)) + 1) / (Real.pi * firstLiMass * G)| ≤
      C * (Real.log G ^ 2 / G ^ 2) := by
  let ν := zeroCountingMeasure zetaZeroData
  have hWindow (G t : ℝ) : zeroCountingMeasure zetaZeroData (Ioc G t) =
      (Zeta23.Ncount G t : ℝ≥0∞) := count_on_window zetaZeroData G t
  let b := Real.log (2 * Real.pi)
  let c := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let : SFinite ν := by
    unfold ν zeroCountingMeasure
    have (n : ℕ) : IsFiniteMeasure
        ((zetaZeroData.multiplicity n : ℝ≥0∞) • Measure.dirac (zetaZeroData.zero n).im) := by
      refine ⟨?_⟩
      rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.natCast_lt_top _
    infer_instance
  obtain ⟨U, D, hU, hD, hRvm⟩ := D5.S3.Weil.ZeroData.CumulativeRvmError.cumulative_rvm_error
  let G₀ := max U (max (Real.exp 1) (Real.exp (b + 1)))
  let K := 4 * D + c * (|b| + 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 < firstLiMass := firstLiMass_pos
  refine ⟨G₀, (2 / firstLiMass) * (4 * D + K / 4),
    hU.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro G hG
  have hUG : U ≤ G := (le_max_left _ _).trans hG
  have hG1 : 1 < G := hU.trans_le hUG
  have hG0 : 0 < G := zero_lt_one.trans hG1
  have hlog : 1 ≤ Real.log G := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hG)
  have hb : b + 1 ≤ Real.log G := by
    rw [← Real.log_exp (b + 1)]
    apply Real.log_le_log (Real.exp_pos _)
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hG)
  have hfinite (t : ℝ) : ν (Ioc G t) ≠ ∞ := by
    change zeroCountingMeasure zetaZeroData (Ioc G t) ≠ ∞
    rw [hWindow]
    simp
  have hcount (t : ℝ) (ht : G < t) :
      |ν.real (Ioc G t) - c * (t * (Real.log t - (b + 1)) -
        G * (Real.log G - (b + 1)))| ≤ D * (Real.log t ^ 2 + Real.log G ^ 2) := by
    have hν : ν.real (Ioc G t) = (Zeta23.Ncount 0 t : ℝ) - (Zeta23.Ncount 0 G : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ))
        (Zeta23.Ncount_add (a := 0) (b := G) (c := t) hG0.le ht.le)
      rw [Nat.cast_add] at h
      change (zeroCountingMeasure zetaZeroData (Ioc G t)).toReal = _
      rw [hWindow, ENNReal.toReal_natCast]
      linarith
    have hE (x : ℝ) (hx : G ≤ x) :
        |(Zeta23.Ncount 0 x : ℝ) - c * x * (Real.log x - (b + 1))| ≤ D * Real.log x ^ 2 := by
      have hx0 := hG0.trans_le hx
      have hr := hRvm x (hUG.trans hx)
      rw [Real.log_div hx0.ne' (by positivity : (2 * Real.pi) ≠ 0)] at hr
      simpa only [c, b, sub_sub] using hr
    rw [hν, show
      (Zeta23.Ncount 0 t : ℝ) - (Zeta23.Ncount 0 G : ℝ) -
        c * (t * (Real.log t - (b + 1)) - G * (Real.log G - (b + 1))) =
      ((Zeta23.Ncount 0 t : ℝ) - c * t * (Real.log t - (b + 1))) -
        ((Zeta23.Ncount 0 G : ℝ) - c * G * (Real.log G - (b + 1))) by ring]
    exact (abs_sub _ _).trans (by rw [mul_add]; exact add_le_add (hE t ht.le) (hE G le_rfl))
  obtain ⟨hI, hIS⟩ := reciprocal_tail_count_error hG0 hlog hb hD hfinite hcount
  obtain ⟨hJ, hJI⟩ := corrected_reciprocal_error hG0 hI
  let I := ∫ t in Ioi G, 1 / t ^ 2 ∂ν
  let J := ∫ t in Ioi G, 1 / (t ^ 2 + 1 / 4) ∂ν
  let S := c * (Real.log G - b + 1) / G
  have hIbig : I ≤ K * Real.log G ^ 2 := by
    have hG2 : 1 ≤ G ^ 2 := by nlinarith
    have hL : 0 ≤ Real.log G ^ 2 := sq_nonneg _
    have hErr : 4 * D * (Real.log G ^ 2 / G ^ 2) ≤ 4 * D * Real.log G ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_self hL hG2
    have hL1 : Real.log G ≤ Real.log G ^ 2 := by nlinarith [sq_nonneg (Real.log G - 1)]
    have hN : 0 ≤ Real.log G - b + 1 := by linarith
    have hS : S ≤ c * ((|b| + 2) * Real.log G ^ 2) := by
      dsimp [S]
      apply (div_le_self (mul_nonneg hc.le hN) hG1.le).trans
      apply mul_le_mul_of_nonneg_left _ hc.le
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log G ^ 2 by linarith) (abs_nonneg b)
      nlinarith [neg_abs_le b]
    calc
      I ≤ |I - S| + S := by linarith [le_abs_self (I - S)]
      _ ≤ 4 * D * Real.log G ^ 2 + c * ((|b| + 2) * Real.log G ^ 2) :=
        add_le_add (hIS.trans hErr) hS
      _ = K * Real.log G ^ 2 := by dsimp [K]; ring
  have hJS : |J - S| ≤ (4 * D + K / 4) * (Real.log G ^ 2 / G ^ 2) := by
    calc
      _ = |(J - I) + (I - S)| := by rw [show J - I + (I - S) = J - S by ring]
      _ ≤ |J - I| + |I - S| := abs_add_le _ _
      _ ≤ 1 / (4 * G ^ 2) * (K * Real.log G ^ 2) +
          4 * D * (Real.log G ^ 2 / G ^ 2) := add_le_add
            (hJI.trans (mul_le_mul_of_nonneg_left hIbig (by positivity))) hIS
      _ = _ := by ring
  have hmass : referenceLaw.real (Ioi G) = (2 / firstLiMass) * J := by
    unfold referenceLaw
    rw [measureReal_def, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hG0.le)]
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / firstLiMass)]
    rw [lintegral_const_mul _ (by fun_prop), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    change (∫⁻ t in Ioi G, ENNReal.ofReal (1 / (t ^ 2 + 1 / 4)) ∂ν).toReal =
      ∫ t in Ioi G, 1 / (t ^ 2 + 1 / 4) ∂ν
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => by positivity) hJ.aestronglyMeasurable).symm
  rw [hmass, show (Real.log (G / (2 * Real.pi)) + 1) / (Real.pi * firstLiMass * G) =
      (2 / firstLiMass) * S by
        dsimp [S, b, c]
        rw [Real.log_div hG0.ne' (by positivity)]
        field_simp [hM.ne', hG0.ne', Real.pi_ne_zero] ]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / firstLiMass), mul_assoc]
  exact mul_le_mul_of_nonneg_left hJS (by positivity)

end

end D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass
