/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Endpoint localization separates the Cauchy alias operator from its compression. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellLocalizedTrace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open ContinuousLinearMap MeasureTheory Filter Real Set TraceClass InnerProductSpace
open scoped Topology InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

open D5.S3.Quantum.Analysis.Hankel

noncomputable section

local notation "μ₁" => (cellMeasure 1)

private theorem cauchyDensity_measurable (b : ℝ) : Measurable (density b) := by
  unfold density
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

private def cellPlaneWave (t x : ℝ) : ℂ := Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)

private theorem unitCellWave_zero_ae : (unitCellWave 0 : ℝ → ℂ) =ᵐ[μ₁] fun _ => 1 := by
  filter_upwards [unitCellWave_ae 0] with x hx
  simpa using hx

/-- Pairing with a localized constant tests the integral of the exact plane wave. -/
private theorem localizedUnitWave_inner {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ) :
    ⟪localizeCell s hs (unitCellWave 0), unitCellWave t⟫_ℂ =
      ∫ x in s, cellPlaneWave t x ∂μ₁ := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [localizeCell_ae hs (unitCellWave 0), unitCellWave_zero_ae,
    unitCellWave_ae t] with x hx hl ht
  rw [hx, RCLike.inner_apply', ht]
  by_cases hm : x ∈ s
  · simp [hm, hl, cellPlaneWave]
  · simp [hm]

/-- A test against two localized constants reads the product of the
two cell integrals in the rank-one wave projection. -/
private theorem unitCellProjection_pairing_localized_rankOne {u v : Set ℝ}
    (hu : MeasurableSet u) (hv : MeasurableSet v) (t : ℝ) :
    tracePairing
      (rankOne ℂ (localizeCell v hv (unitCellWave 0)) (localizeCell u hu (unitCellWave 0)))
      (unitCellProjection t) =
    (∫ x in u, cellPlaneWave t x ∂μ₁) * star (∫ y in v, cellPlaneWave t y ∂μ₁) := by
  rw [unitCellProjection_pairing, rankOne_apply, inner_smul_right,
    ← inner_conj_symm (unitCellWave t) (localizeCell v hv (unitCellWave 0))]
  rw [localizedUnitWave_inner hu, localizedUnitWave_inner hv]
  rfl

private def normalizedWaveMean (s : Set ℝ) (t : ℝ) : ℂ :=
  (Measure.real μ₁ s)⁻¹ • ∫ x in s, cellPlaneWave t x ∂μ₁

private theorem cellPlaneWave_norm (t x : ℝ) : ‖cellPlaneWave t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem cellPlaneWave_continuous (t : ℝ) : Continuous (cellPlaneWave t) := by
  unfold cellPlaneWave
  fun_prop

private theorem normalizedWaveMean_norm_le (s : Set ℝ) (t : ℝ) : ‖normalizedWaveMean s t‖ ≤ 1 := by
  by_cases h : Measure.real μ₁ s = 0
  · simp [normalizedWaveMean, h]
  · have hm := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ₁ s)
      (fun x _ => (cellPlaneWave_norm t x).le)
    rw [normalizedWaveMean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc
      _ ≤ (Measure.real μ₁ s)⁻¹ * (1 * Measure.real μ₁ s) :=
        mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (by positivity))
      _ = 1 := by rw [one_mul, inv_mul_cancel₀ h]

private theorem normalizedWaveMean_sub_le {s : Set ℝ} (hμ : Measure.real μ₁ s ≠ 0) (t a : ℝ)
    {ε : ℝ} (hε : ∀ x ∈ s, ‖cellPlaneWave t x - cellPlaneWave t a‖ ≤ ε) :
    ‖normalizedWaveMean s t - cellPlaneWave t a‖ ≤ ε := by
  have hI : IntegrableOn (cellPlaneWave t) s μ₁ :=
    (integrable_const (1 : ℝ)).mono' (cellPlaneWave_continuous t).aestronglyMeasurable
      (ae_of_all _ fun x => (cellPlaneWave_norm t x).le) |>.integrableOn
  have hDiff :
      normalizedWaveMean s t - cellPlaneWave t a =
        (Measure.real μ₁ s)⁻¹ • ∫ x in s, (cellPlaneWave t x - cellPlaneWave t a) ∂μ₁ := by
    rw [integral_sub hI (integrable_const _), setIntegral_const, smul_sub, smul_smul,
      inv_mul_cancel₀ hμ, one_smul]
    rfl
  rw [hDiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc
    _ ≤ (Measure.real μ₁ s)⁻¹ * (ε * Measure.real μ₁ s) :=
      mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ₁ s) hε)
        (inv_nonneg.mpr (by positivity))
    _ = ε := by field_simp

private def endpointWidth (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem endpointWidth_pos (n : ℕ) : 0 < endpointWidth n := by
  unfold endpointWidth
  positivity

private theorem endpointWidth_le_one (n : ℕ) : endpointWidth n ≤ 1 := by
  unfold endpointWidth
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private def lowerEndpointInterval (n : ℕ) : Set ℝ := Ioo 0 (endpointWidth n)

private def upperEndpointInterval (n : ℕ) : Set ℝ := Ioo (1 - endpointWidth n) 1

private theorem lowerEndpointInterval_mass (n : ℕ) :
    Measure.real μ₁ (lowerEndpointInterval n) = endpointWidth n := by
  have hsub : lowerEndpointInterval n ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.trans_le (endpointWidth_le_one n)⟩
  rw [Measure.real, Measure.restrict_apply (show MeasurableSet (lowerEndpointInterval n) from
    measurableSet_Ioo), inter_eq_left.mpr hsub, lowerEndpointInterval, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal (endpointWidth_pos n).le]

private theorem upperEndpointInterval_mass (n : ℕ) :
    Measure.real μ₁ (upperEndpointInterval n) = endpointWidth n := by
  have hsub : upperEndpointInterval n ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨(sub_nonneg.mpr (endpointWidth_le_one n)).trans_lt hx.1, hx.2⟩
  rw [Measure.real, Measure.restrict_apply (show MeasurableSet (upperEndpointInterval n) from
    measurableSet_Ioo), inter_eq_left.mpr hsub, upperEndpointInterval, Real.volume_Ioo]
  rw [show 1 - (1 - endpointWidth n) = endpointWidth n by ring,
    ENNReal.toReal_ofReal (endpointWidth_pos n).le]

private theorem normalizedWaveMean_tendsto {u : ℕ → Set ℝ} {a : ℝ}
    (hn : ∀ n, Measure.real μ₁ (u n) ≠ 0)
    (hclose : ∀ n x, x ∈ u n → dist x a ≤ endpointWidth n) (t : ℝ) :
    Tendsto (fun n => normalizedWaveMean (u n) t) atTop (𝓝 (cellPlaneWave t a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hca := (cellPlaneWave_continuous t).continuousAt (x := a)
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨δ, hδ, hdc⟩ := hca (ε / 2) (by positivity)
  have hwidth : Tendsto endpointWidth atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [((tendsto_order.1 hwidth).2 _ hδ)] with n hnδ
  rw [dist_eq_norm]
  apply (normalizedWaveMean_sub_le (hn n) t a (ε := ε / 2) ?_).trans_lt (by linarith)
  intro x hx
  have hd := hdc ((hclose n x hx).trans_lt hnδ)
  simpa only [dist_eq_norm] using hd.le

private theorem lowerEndpoint_mean_tendsto (t : ℝ) :
    Tendsto (fun n => normalizedWaveMean (lowerEndpointInterval n) t) atTop (𝓝 1) := by
  have h (n : ℕ) : Measure.real μ₁ (lowerEndpointInterval n) ≠ 0 :=
    (lowerEndpointInterval_mass n).trans_ne (endpointWidth_pos n).ne'
  have hh (n : ℕ) (x : ℝ) (hx : x ∈ lowerEndpointInterval n) : dist x 0 ≤ endpointWidth n := by
    rw [Real.dist_0_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  simpa [cellPlaneWave] using normalizedWaveMean_tendsto h hh t

private theorem upperEndpoint_mean_tendsto (t : ℝ) :
    Tendsto (fun n => normalizedWaveMean (upperEndpointInterval n) t) atTop
      (𝓝 (Complex.exp (Complex.I * t))) := by
  have h (n : ℕ) : Measure.real μ₁ (upperEndpointInterval n) ≠ 0 :=
    (upperEndpointInterval_mass n).trans_ne (endpointWidth_pos n).ne'
  have hh (n : ℕ) (x : ℝ) (hx : x ∈ upperEndpointInterval n) : dist x 1 ≤ endpointWidth n := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2), neg_sub]
    have hlow : 1 - endpointWidth n < x := hx.1
    linarith
  simpa [cellPlaneWave, mul_comm Complex.I (t : ℂ)] using normalizedWaveMean_tendsto h hh t

private abbrev CellTrace := TraceClass (Cell 1)

private def endpointProbe (n : ℕ) : CellTrace →L[ℂ] ℂ :=
  (((endpointWidth n)⁻¹ ^ 2 : ℝ) : ℂ) • TraceClass.tracePairing
    (rankOne ℂ
      (localizeCell (lowerEndpointInterval n) measurableSet_Ioo (unitCellWave 0))
      (localizeCell (upperEndpointInterval n) measurableSet_Ioo (unitCellWave 0)))

/-- The normalized localized matrix element is a product of two wave means. -/
private theorem endpointProbe_projection (n : ℕ) (t : ℝ) :
    endpointProbe n (unitCellProjection t) =
      normalizedWaveMean (upperEndpointInterval n) t *
        star (normalizedWaveMean (lowerEndpointInterval n) t) := by
  have h := unitCellProjection_pairing_localized_rankOne
    (u := upperEndpointInterval n) (v := lowerEndpointInterval n)
    (by exact measurableSet_Ioo) (by exact measurableSet_Ioo) t
  rw [endpointProbe, smul_apply, h]
  simp only [normalizedWaveMean, upperEndpointInterval_mass, lowerEndpointInterval_mass,
    Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  push_cast
  ring

private theorem endpointProbe_projection_norm_le (n : ℕ) (t : ℝ) :
    ‖endpointProbe n (unitCellProjection t)‖ ≤ 1 := by
  rw [endpointProbe_projection, norm_mul, norm_star]
  exact mul_le_mul (normalizedWaveMean_norm_le _ _) (normalizedWaveMean_norm_le _ _)
    (norm_nonneg _) zero_le_one |>.trans_eq (one_mul _)

private theorem endpointProbe_projection_tendsto (t : ℝ) :
    Tendsto (fun n => endpointProbe n (unitCellProjection t)) atTop
      (𝓝 (Complex.exp (Complex.I * t))) := by
  simp_rw [endpointProbe_projection]
  have h := (continuous_star.tendsto (1 : ℂ)).comp (lowerEndpoint_mean_tendsto t)
  simpa only [Function.comp_def, star_one, mul_one] using (upperEndpoint_mean_tendsto t).mul h

private theorem density_nonneg' {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ density b t := by
  unfold density
  split
  · positivity
  · exact le_rfl

private theorem endpointProbe_oscillation {b : ℝ} (hb : 0 < b) (θ : ℝ) (n : ℕ) :
    endpointProbe n (equalCellOscillation b θ) =
      ((2 * π : ℝ) : ℂ) * (∑' j : ℤ, (density b (θ + 2 * π * j) : ℂ) *
        endpointProbe n (unitCellProjection (θ + 2 * π * j))) -
      ∫ t, (density b t : ℂ) * endpointProbe n (unitCellProjection t) := by
  let P := 2 * π
  let Q := unitCellProjection
  let T := endpointProbe n
  have hP : 0 < P := by dsimp [P]; positivity
  have hsum : Summable (fun j : ℤ => density b (θ + P * j) • Q (θ + P * j)) := by
    apply Summable.of_norm_bounded (aliasDensity_summable hP hb θ)
    intro j
    rw [norm_smul, unitCellProjection_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (density_nonneg' hb _)]
  have hint : Integrable (fun t => density b t • Q t) :=
    (canonicalDensity_integrable hb).smul_bdd 1 unitCellProjection_lipschitz.continuous.aestronglyMeasurable
      (ae_of_all _ fun t => (unitCellProjection_norm t).le)
  change T (P • (∑' j : ℤ, density b (θ + P * j) • Q (θ + P * j)) -
      ∫ t, density b t • Q t) = _
  rw [map_sub, ← T.integral_comp_comm hint, map_smul_of_tower, T.map_tsum hsum]
  simp_rw [map_smul_of_tower, Complex.real_smul]
  rfl

/-- The unit-lag scalar kernel separation is visible to the actual
trace-class operator, by testing localized constants at the cell endpoints. -/
private theorem equalCellOscillation_ne_zero_of_equal_mass {b θ : ℝ} (hb : 0 < b)
    (hmass : aliasMass (2 * π) b θ = 1) : equalCellOscillation b θ ≠ 0 := by
  intro hz
  let P := 2 * π
  let p (n : ℕ) (t : ℝ) := endpointProbe n (unitCellProjection t)
  let e (t : ℝ) := Complex.exp (Complex.I * t)
  let g (n : ℕ) (t : ℝ) := (density b t : ℂ) * p n t
  let gLimit (t : ℝ) := (density b t : ℂ) * e t
  have hP : 0 < P := by dsimp [P]; positivity
  have hp (t : ℝ) : Tendsto (fun n => p n t) atTop (𝓝 (e t)) :=
    endpointProbe_projection_tendsto t
  have hpoint (t : ℝ) : Tendsto (fun n => g n t) atTop (𝓝 (gLimit t)) :=
    tendsto_const_nhds.mul (hp t)
  have hbound (n : ℕ) (t : ℝ) : ‖g n t‖ ≤ density b t := by
    change ‖(density b t : ℂ) * p n t‖ ≤ density b t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (density_nonneg' hb t)]
    exact mul_le_of_le_one_right (density_nonneg' hb t) (endpointProbe_projection_norm_le n t)
  have hmeas (n : ℕ) : AEStronglyMeasurable (g n) volume := by
    have hd : Measurable (fun t => (density b t : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (cauchyDensity_measurable b)
    have hp' : Continuous (p n) :=
      (endpointProbe n).continuous.comp unitCellProjection_lipschitz.continuous
    exact (hd.stronglyMeasurable.mul hp'.stronglyMeasurable).aestronglyMeasurable
  have hi : Tendsto (fun n => ∫ t, g n t) atTop (𝓝 (∫ t, gLimit t)) :=
    tendsto_integral_of_dominated_convergence (density b) hmeas (canonicalDensity_integrable hb)
      (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hpoint)
  have hs : Tendsto (fun n => ∑' j : ℤ, g n (θ + P * j)) atTop
      (𝓝 (∑' j : ℤ, gLimit (θ + P * j))) := by
    exact tendsto_tsum_of_dominated_convergence (aliasDensity_summable hP hb θ)
      (fun j => hpoint (θ + P * j)) (Eventually.of_forall fun n j => hbound n (θ + P * j))
  have hseq (n : ℕ) : ((P : ℝ) : ℂ) * (∑' j : ℤ, g n (θ + P * j)) =
      ∫ t, g n t := by
    apply sub_eq_zero.mp
    exact (endpointProbe_oscillation hb θ n).symm.trans (by rw [hz, map_zero])
  have hl : Tendsto (fun n => ((P : ℝ) : ℂ) * (∑' j : ℤ, g n (θ + P * j))) atTop
      (𝓝 (((P : ℝ) : ℂ) * (∑' j : ℤ, gLimit (θ + P * j)))) := tendsto_const_nhds.mul hs
  have heq := tendsto_nhds_unique hl (hi.congr fun n => (hseq n).symm)
  have hgap := equalMass_kernel_separation hb hmass.ge
  change ‖∫ t, gLimit t‖ < ‖((P : ℝ) : ℂ) * (∑' j : ℤ, gLimit (θ + P * j))‖ at hgap
  rw [heq] at hgap
  exact (lt_irrefl _) hgap

/-- The signed alias sum differs from the continuous compression at every real phase. -/
theorem equalCellOscillation_ne_zero {b φ : ℝ} (hb : 0 < b) : equalCellOscillation b φ ≠ 0 := by
  by_cases hmass : aliasMass (2 * π) b φ = 1
  · exact equalCellOscillation_ne_zero_of_equal_mass hb hmass
  · intro hzero
    have htrace := trace_equalCellOscillation_eq hb φ
    rw [hzero, map_zero] at htrace
    exact hmass (Complex.ofReal_injective (sub_eq_zero.mp htrace.symm))

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
