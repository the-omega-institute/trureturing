namespace ScaleGammaSpectralDraft

/-- The rate-one Gamma density on the positive half-line. -/
def density (a u v : ℝ) : ℝ :=
  (Real.Gamma (a * u))⁻¹ * v ^ (a * u - 1) * Real.exp (-v)

private theorem density_integrable {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    IntegrableOn (density a u) (Ioi 0) := by
  have h := (gamma_absolute (mul_pos ha hu) zero_lt_one).mono_set Ioi_subset_Ici_self
  change Integrable (fun v : ℝ => (Real.Gamma (a * u))⁻¹ * v ^ (a * u - 1) *
    Real.exp (-v)) (volume.restrict (Ioi 0))
  simpa only [neg_mul, one_mul, mul_assoc] using
    h.const_mul (Real.Gamma (a * u))⁻¹

private theorem density_nonnegative {a u v : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hv : v ∈ Ioi (0 : ℝ)) : 0 ≤ density a u v := by
  have hv' : 0 < v := hv
  unfold density
  positivity

/-- Absolute summability of the coefficients permits Gamma averaging term by term
for a countable spectrum in the open critical strip. -/
theorem gamma_average_mode_series {ι : Type*} [Countable ι] {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (ρ c : ι → ℂ)
    (hstrip : ∀ i, 0 < (ρ i).re ∧ (ρ i).re ≤ 1)
    (hc : Summable (fun i => ‖c i‖)) :
    (∫ v : ℝ in Ioi 0, (density a u v : ℂ) *
        ∑' i, c i * Complex.exp (ρ i * ((u : ℂ) - v))) =
      ∑' i, c i * Complex.exp ((ρ i - (a : ℂ) * Complex.log (1 + ρ i)) * u) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (i : ι) (v : ℝ) : ℂ :=
    c i * ((density a u v : ℂ) * Complex.exp (ρ i * ((u : ℂ) - v)))
  have hDensity : Integrable (density a u) μ := density_integrable ha hu
  have hb (i : ι) : ∀ᵐ v : ℝ ∂μ, ‖F i v‖ ≤ (‖c i‖ * Real.exp u) * density a u v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hv' : 0 ≤ v := (show 0 < v from hv).le
    have he₀ : (ρ i).re * u ≤ u := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hstrip i).2 hu.le
    have he₁ : (ρ i).re * v ≥ 0 := mul_nonneg (hstrip i).1.le hv'
    have he : (ρ i).re * (u - v) ≤ u := by nlinarith only [he₀, he₁]
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (density_nonnegative ha hu hv), Complex.norm_exp, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_self,
      mul_zero, sub_zero]
    calc
      _ ≤ ‖c i‖ * (density a u v * Real.exp u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
            (density_nonnegative ha hu hv)) (norm_nonneg _)
      _ = _ := by ring
  have hboundIntegrable (i : ι) :
      Integrable (fun v : ℝ => (‖c i‖ * Real.exp u) * density a u v) μ :=
    hDensity.const_mul _
  have hF (i : ι) : Integrable (F i) μ := by
    apply (hboundIntegrable i).mono'
    · have hmeas : Measurable (F i) := by simp only [F, density]; fun_prop
      exact hmeas.aestronglyMeasurable
    · exact hb i
  have hIntegral (i : ι) :
      (∫ v : ℝ, ‖F i v‖ ∂μ) ≤ ‖c i‖ * (Real.exp u * ∫ v, density a u v ∂μ) := by
    calc
      _ ≤ ∫ v, (‖c i‖ * Real.exp u) * density a u v ∂μ :=
        integral_mono_ae (hF i).norm (hboundIntegrable i) (hb i)
      _ = _ := by rw [integral_const_mul, mul_assoc]
  have hSum : Summable (fun i => ∫ v : ℝ, ‖F i v‖ ∂μ) :=
    (hc.mul_right _).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hIntegral
  have hPointwise (v : ℝ) : (density a u v : ℂ) *
      (∑' i, c i * Complex.exp (ρ i * ((u : ℂ) - v))) = ∑' i, F i v := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [F]
    ring
  simp_rw [hPointwise]
  rw [← integral_tsum_of_summable_integral_norm hF hSum]
  apply tsum_congr
  intro i
  dsimp only [F, μ]
  rw [integral_const_mul]
  congr 1
  exact gamma_average_mode hu ha (hstrip i).1

end ScaleGammaSpectralDraft
