namespace ScaleGammaSpectralDraft

open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualData actualZero
  actualOccurrenceEquiv firstLiMass)

private theorem density_mass {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (∫ v : ℝ in Ioi 0, density a u v) = 1 := by
  simp only [density, mul_assoc]
  rw [integral_const_mul]
  rw [show (fun v : ℝ => v ^ (a * u - 1) * Real.exp (-v)) =
      (fun v : ℝ => v ^ (a * u - 1) * Real.exp (-(1 * v))) by
    funext v
    rw [one_mul]]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (mul_pos ha hu) zero_lt_one]
  simp [(Real.Gamma_pos_of_pos (mul_pos ha hu)).ne']

private def rampErrorBound : ℝ :=
  |Real.log (2 * Real.pi)| + |1 - Real.log 2| +
    (1 + |1 + Real.eulerMascheroniConstant| + |(101 / 100 : ℝ) * firstLiMass|)

private theorem ramp_error_bound (y : ℝ) :
    ‖(U (Real.exp y) : ℂ) - actualH y‖ ≤ rampErrorBound := by
  by_cases hy : 0 < y
  · rw [actual_integrated_explicit_formula hy, ← Complex.ofReal_sub]
    rw [show U (Real.exp y) - (U (Real.exp y) - Real.log (2 * Real.pi) + trivialT y) =
      Real.log (2 * Real.pi) - trivialT y by ring, Complex.norm_real, Real.norm_eq_abs]
    have hT : |trivialT y| ≤ |1 - Real.log 2| :=
      (abs_of_nonneg (trivialT_nonneg hy.le)).le.trans
        ((trivialT_le_mass hy.le).trans (le_abs_self _))
    unfold rampErrorBound
    linarith [abs_sub (Real.log (2 * Real.pi)) (trivialT y),
      abs_nonneg (1 + Real.eulerMascheroniConstant),
      abs_nonneg ((101 / 100 : ℝ) * firstLiMass)]
  · have hy' : y ≤ 0 := le_of_not_gt hy
    have hexp : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy'
    have hpart : mangoldtPart (Real.exp y) = 0 := by
      unfold mangoldtPart
      have hz (n : ℕ) : mangoldtRamp n (Real.exp y) = 0 := by
        rcases n with _ | n
        · simp [mangoldtRamp]
        rcases n with _ | n
        · simp [mangoldtRamp]
        apply ramp_zero_of_lt (Real.exp_pos _).le
        exact hexp.trans_lt (by exact_mod_cast (show 1 < n + 1 + 1 by omega))
      simp only [hz, tsum_zero]
    have hlog : -(Real.exp y * y) ≤ 1 := by
      have h₁ : -y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg y)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₂
      linarith only [h₂]
    have hU : |U (Real.exp y)| ≤ 1 + |1 + Real.eulerMascheroniConstant| := by
      rw [U_eq_complete_ramps (Real.exp_pos _).le, hpart, Real.log_exp, zero_sub]
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_nonneg _) hy')), abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact add_le_add hlog
        (mul_le_of_le_one_right (abs_nonneg _) hexp)
    have hH : ‖actualH y‖ ≤ |(101 / 100 : ℝ) * firstLiMass| := by
      simpa only [max_eq_right hy', Real.exp_zero, mul_one] using
        (actualH_bound y).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _))
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold rampErrorBound
    linarith [abs_nonneg (Real.log (2 * Real.pi)), abs_nonneg (1 - Real.log 2)]

/-- The actual Robin ramp averaged against the causal rate-one Gamma kernel. -/
def gammaRampAverage (a u : ℝ) : ℂ :=
  ∫ v : ℝ in Ioi 0, (density a u v : ℂ) * (U (Real.exp (u - v)) : ℂ)

/-- The Gamma average of the actual Robin ramp has the transformed complete
nontrivial-zero spectrum, with a remainder bounded uniformly in scale and shape. -/
theorem gamma_ramp_actual_expansion :
    ∃ C : ℝ, ∀ {a u : ℝ}, 0 < a → 0 < u →
      ‖gammaRampAverage a u -
        ∑' k : ℕ, actualCoeff k * Complex.exp
          ((actualZero k - (a : ℂ) * Complex.log (1 + actualZero k)) * u)‖ ≤ C := by
  refine ⟨rampErrorBound, ?_⟩
  intro a u ha hu
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (v : ℝ) : ℂ := (density a u v : ℂ) * (U (Real.exp (u - v)) : ℂ)
  let H (v : ℝ) : ℂ := (density a u v : ℂ) * actualH (u - v)
  have hdensity : Measurable (fun v : ℝ => (density a u v : ℂ)) := by
    unfold density
    fun_prop
  have hFmeas : Measurable F := by
    have hU : Continuous (fun v : ℝ => U (Real.exp (u - v))) :=
      U_exp_continuous.comp (continuous_const.sub continuous_id)
    exact hdensity.mul (Complex.continuous_ofReal.measurable.comp hU.measurable)
  have hHmeas : Measurable H := by
    have hHcont : Continuous (fun v : ℝ => actualH (u - v)) :=
      actualH_continuous.comp (continuous_const.sub continuous_id)
    exact hdensity.mul hHcont.measurable
  have habs : ∀ᵐ v : ℝ ∂μ, ‖F v - H v‖ ≤ rampErrorBound * density a u v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    dsimp only [F, H]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (density_nonnegative ha hu hv), mul_comm rampErrorBound]
    exact mul_le_mul_of_nonneg_left (ramp_error_bound (u - v))
      (density_nonnegative ha hu hv)
  have hDensity : Integrable (density a u) μ := density_integrable ha hu
  have hE : Integrable (F - H) μ :=
    (hDensity.const_mul rampErrorBound).mono'
      (hFmeas.sub hHmeas).aestronglyMeasurable habs
  have hbound : ∀ᵐ v : ℝ ∂μ,
      ‖H v‖ ≤ ((101 / 100 : ℝ) * firstLiMass * Real.exp u) * density a u v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have h₀ : 0 ≤ (101 / 100 : ℝ) * firstLiMass := by
      exact mul_nonneg (by norm_num)
        D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds.firstLiMass_pos.le
    have hv' : 0 < v := hv
    have hm : max (u - v) 0 ≤ u := max_le (by linarith) hu.le
    dsimp only [H]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (density_nonnegative ha hu hv), mul_comm _ (density a u v)]
    exact mul_le_mul_of_nonneg_left
      ((actualH_bound (u - v)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) h₀))
      (density_nonnegative ha hu hv)
  have hH : Integrable H μ := (hDensity.const_mul _).mono' hHmeas.aestronglyMeasurable hbound
  have hF : Integrable F μ := by
    convert hE.add hH using 1
    ext v
    exact (sub_add_cancel (F v) (H v)).symm
  have hSpectrum :
      (∫ v : ℝ, H v ∂μ) =
        ∑' k : ℕ, actualCoeff k * Complex.exp
          ((actualZero k - (a : ℂ) * Complex.log (1 + actualZero k)) * u) := by
    have hstrip (k : ℕ) : 0 < (actualZero k).re ∧ (actualZero k).re ≤ 1 := by
      obtain ⟨hpos, hlt⟩ := (actualData.zero_isNontrivial
        (actualOccurrenceEquiv k).1).2
      exact ⟨hpos, hlt.le⟩
    simpa only [H, μ, actualH, Complex.ofReal_sub, mul_comm _ (actualZero _)] using
      gamma_average_mode_series ha hu actualZero actualCoeff hstrip
        actualCoeff_hasSum.summable.norm
  rw [← hSpectrum]
  change ‖(∫ v : ℝ, F v ∂μ) - ∫ v : ℝ, H v ∂μ‖ ≤ rampErrorBound
  rw [← integral_sub hF hH]
  calc
    _ ≤ ∫ v : ℝ, ‖F v - H v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, rampErrorBound * density a u v ∂μ :=
      integral_mono_ae hE.norm (hDensity.const_mul _) habs
    _ = _ := by
      rw [integral_const_mul]
      change rampErrorBound * (∫ v : ℝ in Ioi 0, density a u v) = _
      rw [density_mass ha hu, mul_one]

end ScaleGammaSpectralDraft
