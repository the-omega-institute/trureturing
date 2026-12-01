namespace ScaleGammaSpectralDraft

open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open D5.S3.Weil.Mertens.IntegratedExplicit (actualH actualH_bound U_exp_continuous)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)

/-- A strictly positive cutoff exponent using the strip of nontrivial zeros. -/
def unconditionalCutoffExponent (a : ℝ) : ℝ := Real.exp (-(2 / a))

private theorem unconditionalCutoffExponent_pos (a : ℝ) :
    0 < unconditionalCutoffExponent a := Real.exp_pos _

private theorem unconditionalCutoffExponent_lt_one {a : ℝ} (ha : 0 < a) :
    unconditionalCutoffExponent a < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact neg_lt_zero.mpr (div_pos (by norm_num) ha)

/-- Removing the small Gamma shifts down to a strict power cutoff changes
the actual ramp average by an absolute bounded quantity. -/
theorem gamma_ramp_unconditional_power_cutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a u : ℝ}, 0 < a → 0 < u →
      |(gammaRampAverage a u).re -
          ∫ v : ℝ in Ioi (unconditionalCutoffExponent a * u),
            density a u v * U (Real.exp (u - v))| ≤ C := by
  let B := rampErrorBound
  let M : ℝ := (101 / 100) * firstLiMass
  have hB : 0 ≤ B := by
    exact (norm_nonneg _).trans (ramp_error_bound 0)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) firstLiMass_pos.le
  have hU (y : ℝ) : |U (Real.exp y)| ≤ B + M * Real.exp (max y 0) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    calc
      _ ≤ ‖(U (Real.exp y) : ℂ) - actualH y‖ + ‖actualH y‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((U (Real.exp y) : ℂ) - actualH y) (actualH y)
      _ ≤ _ := add_le_add (ramp_error_bound y) (actualH_bound y)
  refine ⟨B + M, add_nonneg hB hM, ?_⟩
  intro a u ha hu
  let d := unconditionalCutoffExponent a
  let t := Real.exp (2 / a)
  have hd : 0 ≤ d := (unconditionalCutoffExponent_pos a).le
  have hdt : d < 1 := unconditionalCutoffExponent_lt_one ha
  have ht : 0 < t := Real.exp_pos _
  have hdt_mul : t * d = 1 := by
    dsimp only [d, t, unconditionalCutoffExponent]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let F (v : ℝ) := density a u v * U (Real.exp (u - v))
  let short := Ioc (0 : ℝ) (d * u)
  let long := Ioi (d * u)
  have hx : 0 ≤ d * u := mul_nonneg hd hu.le
  have hF : IntegrableOn F (Ioi 0) := by
    apply ((density_integrable ha hu).const_mul (B + M * Real.exp u)).mono'
    · have hmeasDensity : Measurable (density a u) := by unfold density; fun_prop
      exact (hmeasDensity.mul
        (U_exp_continuous.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv' : 0 < v := hv
      have hdom := (hU (u - v)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (max_le (sub_le_self _ hv'.le) hu.le)) hM) B)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonnegative ha hu hv), mul_comm (B + _)]
      exact mul_le_mul_of_nonneg_left hdom (density_nonnegative ha hu hv)
  have hShort : IntegrableOn F short := hF.mono_set Ioc_subset_Ioi_self
  have hLong : IntegrableOn F long := hF.mono_set (Ioi_subset_Ioi hx)
  have havg : (gammaRampAverage a u).re = ∫ v in Ioi 0, F v := by
    simp only [gammaRampAverage, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, F]
  rw [havg]
  change |(∫ v in Ioi 0, F v) - ∫ v in long, F v| ≤ B + M
  rw [← Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hShort hLong, add_sub_cancel_right]
  have hbase : IntegrableOn (density a u) short :=
    (density_integrable ha hu).mono_set Ioc_subset_Ioi_self
  have hweight : IntegrableOn (fun v => density a u v * Real.exp (-(1 : ℝ) * v)) short :=
    (density_mul_exp_integrable ha hu (by norm_num : (0 : ℝ) < 1 + 1)).mono_set Ioc_subset_Ioi_self
  have hsmall (v : ℝ) (hv : v ∈ short) :
      |F v| ≤ B * density a u v +
        (M * Real.exp u) * (density a u v * Real.exp (-(1 : ℝ) * v)) := by
    have hpos : 0 < v := hv.1
    have hvu : v ≤ u := hv.2.trans (mul_le_of_le_one_left hu.le hdt.le)
    have hbound := hU (u - v)
    rw [max_eq_left (sub_nonneg.mpr hvu)] at hbound
    have hnonneg := density_nonnegative ha hu (show v ∈ Ioi (0 : ℝ) from hpos)
    dsimp only [F]
    rw [abs_mul, abs_of_nonneg hnonneg]
    calc
      _ ≤ density a u v * (B + M * Real.exp (u - v)) :=
        mul_le_mul_of_nonneg_left hbound hnonneg
      _ = _ := by rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul, one_mul]; ring
  have hMass : (∫ v in short, density a u v) ≤ 1 := by
    rw [← density_mass ha hu]
    refine setIntegral_mono_set (density_integrable ha hu) ?_ (ae_of_all _ Ioc_subset_Ioi_self)
    change ∀ᵐ v : ℝ ∂(volume.restrict (Ioi 0)), 0 ≤ density a u v
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun _ hv => density_nonnegative ha hu hv
  have hMoment : Real.exp u *
      (∫ v in short, density a u v * Real.exp (-(1 : ℝ) * v)) ≤ 1 := by
    have htilt := gamma_short_real_moment ha hu ht.le hd
      (by norm_num : (0 : ℝ) < 1 + 1) (show 0 < 1 + (1 + t) by positivity)
    have hlog : 2 / a ≤ Real.log (1 + (1 + t)) := by
      rw [← Real.log_exp (2 / a)]
      exact Real.log_le_log ht (by change t ≤ 1 + (1 + t); linarith)
    have hlog' := mul_le_mul_of_nonneg_left hlog ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at hlog'
    calc
      _ ≤ Real.exp u * Real.exp ((t * d - a * Real.log (1 + (1 + t))) * u) :=
        mul_le_mul_of_nonneg_left htilt (Real.exp_nonneg _)
      _ ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff, hdt_mul]
        have h := mul_le_mul_of_nonneg_right hlog' hu.le
        linarith only [h]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v in short, ‖F v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in short, B * density a u v +
        (M * Real.exp u) * (density a u v * Real.exp (-(1 : ℝ) * v)) := by
      apply integral_mono_ae hShort.norm ((hbase.const_mul B).add (hweight.const_mul _))
      change ∀ᵐ v : ℝ ∂(volume.restrict (Ioc 0 (d * u))),
        ‖F v‖ ≤ B * density a u v +
          (M * Real.exp u) * (density a u v * Real.exp (-(1 : ℝ) * v))
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun v hv => by simpa only [Real.norm_eq_abs] using hsmall v hv
    _ ≤ B + M := by
      rw [integral_add (hbase.const_mul B) (hweight.const_mul _),
        integral_const_mul, integral_const_mul, mul_assoc]
      exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMass hB)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMoment hM)

end ScaleGammaSpectralDraft
