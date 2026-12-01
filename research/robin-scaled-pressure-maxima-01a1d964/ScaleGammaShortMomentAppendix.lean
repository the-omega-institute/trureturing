namespace ScaleGammaSpectralDraft

private theorem density_realLaplace {a u s : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hs : 0 < 1 + s) :
    (∫ v : ℝ in Ioi 0, density a u v * Real.exp (-s * v)) =
      Real.exp (-(a * u) * Real.log (1 + s)) := by
  have he (v : ℝ) : density a u v * Real.exp (-s * v) =
      (Real.Gamma (a * u))⁻¹ * (v ^ (a * u - 1) * Real.exp (-((1 + s) * v))) := by
    unfold density
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp_rw [he]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (mul_pos ha hu) hs,
    mul_comm _ (Real.Gamma _), ← mul_assoc,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos (mul_pos ha hu)).ne', one_mul,
    Real.rpow_def_of_pos (one_div_pos.mpr hs), one_div, Real.log_inv]
  congr 1
  ring

private theorem density_mul_exp_integrable {a u s : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hs : 0 < 1 + s) :
    IntegrableOn (fun v : ℝ => density a u v * Real.exp (-s * v)) (Ioi 0) := by
  have he (v : ℝ) : density a u v * Real.exp (-s * v) =
      (Real.Gamma (a * u))⁻¹ * (v ^ (a * u - 1) * Real.exp (-(1 + s) * v)) := by
    unfold density
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp_rw [he]
  exact ((gamma_absolute (mul_pos ha hu) hs).mono_set Ioi_subset_Ici_self).const_mul _

/-- The exact exponential tilt estimate for the mass below a logarithmic cutoff. -/
theorem gamma_short_real_moment {a u s t d : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hs : 0 < 1 + s) (hst : 0 < 1 + (s + t)) :
    (∫ v : ℝ in Ioc 0 (d * u), density a u v * Real.exp (-s * v)) ≤
      Real.exp ((t * d - a * Real.log (1 + (s + t))) * u) := by
  let f (v : ℝ) := density a u v * Real.exp (-s * v)
  let g (v : ℝ) := density a u v * Real.exp (-(s + t) * v)
  let μ := volume.restrict (Ioc 0 (d * u))
  have hf : Integrable f μ :=
    (density_mul_exp_integrable ha hu hs).mono_set Ioc_subset_Ioi_self
  have hg : IntegrableOn g (Ioi 0) := density_mul_exp_integrable ha hu hst
  calc
    _ = ∫ v : ℝ, f v ∂μ := rfl
    _ ≤ ∫ v : ℝ, Real.exp (t * d * u) * g v ∂μ := by
      refine integral_mono_ae hf ((hg.mono_set Ioc_subset_Ioi_self).const_mul _) ?_
      change ∀ᵐ v : ℝ ∂(volume.restrict (Ioc 0 (d * u))),
        f v ≤ Real.exp (t * d * u) * g v
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with v hv
      have hv' : v ∈ Ioc (0 : ℝ) (d * u) := hv
      have htv : t * v ≤ t * d * u := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hv'.2 ht
      have he : Real.exp (-s * v) ≤ Real.exp (t * d * u) * Real.exp (-(s + t) * v) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [htv]
      dsimp only [f, g]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left he (density_nonnegative ha hu hv'.1)
    _ = Real.exp (t * d * u) * ∫ v in Ioc 0 (d * u), g v := integral_const_mul _ _
    _ ≤ Real.exp (t * d * u) * ∫ v in Ioi 0, g v := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      refine setIntegral_mono_set hg ?_ (ae_of_all _ Ioc_subset_Ioi_self)
      change ∀ᵐ v : ℝ ∂(volume.restrict (Ioi 0)), 0 ≤ g v
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun v hv =>
        mul_nonneg (density_nonnegative ha hu hv) (Real.exp_nonneg _)
    _ = _ := by
      dsimp only [g]
      rw [density_realLaplace ha hu hst, ← Real.exp_add]
      congr 1
      ring

end ScaleGammaSpectralDraft
