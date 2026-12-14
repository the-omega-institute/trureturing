/- GID: D5/S3/Quantum/AURICOmega/NativeClock/ZetaPrimePairEndpoint
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Same-ordinate calibration of bilateral gates by the positive zeta-zero sample. -/

import D5.S3.Quantum.AURICOmega.NativeClock.SameOrdinateCalibration
import D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff
import D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum

/-! The same-ordinate label and endpoint limits for the positive zeta-zero spectrum. -/

open Complex Filter Topology
open D5.S3.Quantum.AURICOmega.NativeClock.SameOrdinateCalibration
open D5.S3.Quantum.AURICOmega.NativeClock.ProjectiveDepthTwo
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation (realEndpoint)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open scoped ComplexConjugate ENNReal
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness (PositiveZetaZero ordinate)
open D5.S3.Analytic.Oscillation.OrdinateCounting (CountAsymptotic Spectrum)
open D5.S3.Weil.DirichletPolynomialMeanSquare (phase)
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder (positiveCutoff)
open D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff (actual_fixed_phase_tendsto)

noncomputable section

namespace D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint

private abbrev cut := positiveCutoff riemannHypothesis
private abbrev weight (j : PositiveZetaZero) := Zeta23.zeroMult j.val

private theorem height_over_count_tendsto_zero {count : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hN : Tendsto (fun t : ℝ => count t / (t * Real.log t)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => t / count t) atTop (𝓝 0) := by
  have hInv := hN.inv₀ hc.ne'
  have hLog := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hprod := hInv.mul hLog
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hl := (Real.log_pos ht).ne'
  dsimp only [Function.comp_apply]
  by_cases hcount : count t = 0
  · simp [hcount]
  · field_simp [hcount,hl]

private theorem eventually_weighted_count_ne_zero {cut : ℝ → Finset α} {w : α → ℕ} {C : ℝ}
    (hC : 0 < C)
    (hcount : Tendsto (fun H : ℝ => ((∑ j ∈ cut H, w j : ℕ) : ℝ) / (H * Real.log H))
      atTop (𝓝 C)) :
    ∀ᶠ H : ℝ in atTop, (∑ j ∈ cut H, w j) ≠ 0 := by
  filter_upwards [hcount.eventually (lt_mem_nhds hC)] with H hp
  intro hz
  simp [hz] at hp

private theorem cutoffPhaseSum_inv (cut : ℝ → Finset α) (w : α → ℕ) (ordinate : α → ℝ)
    (x H : ℝ) : cutoffPhaseSum cut w ordinate x H = conj (cutoffPhaseSum cut w ordinate x⁻¹ H) := by
  simp only [cutoffPhaseSum, map_sum, map_mul, map_natCast, ← exp_conj, conj_ofReal, conj_I,
    Real.log_inv, ofReal_neg, map_neg]
  congr 1 with j
  congr 2
  ring

private theorem zero_count_limit :
    Tendsto (fun H : ℝ => ((∑ j ∈ cut H, weight j : ℕ) : ℝ) / (H * Real.log H))
      atTop (𝓝 (1/(2*Real.pi))) := by
  have h := zetaSpectrum_countAsymptotic riemannHypothesis
  change Tendsto (fun H : ℝ => ((∑ j ∈ cut H, weight j : ℕ) : ℝ) / (H * Real.log H))
    atTop (𝓝 (1/(2*Real.pi))) at h
  exact h

private theorem zero_phase_limit (x : ℝ) (hx : 1 < x) :
    ∃ A : ℂ, Tendsto (fun H : ℝ => cutoffPhaseSum cut weight ordinate x H / (H : ℂ))
      atTop (𝓝 A) := by
  exact ⟨_, by simpa only [cutoffPhaseSum, phase] using actual_fixed_phase_tendsto hx⟩

private theorem zero_mode_bound (k : Fin 2 → ℤ) (hk : k ≠ 0) :
    ∃ M : ℝ, ∀ᶠ H : ℝ in atTop,
      ‖cutoffPhaseSum cut weight ordinate (primePairMode k) H / (H : ℂ)‖ ≤ M := by
  let x := primePairMode k
  have hx : 0 < x := primePairMode_pos k
  have hne : x ≠ 1 := primePairMode_ne_one hk
  obtain ⟨A, hA⟩ : ∃ A : ℂ, Tendsto (fun H : ℝ =>
      cutoffPhaseSum cut weight ordinate x H / (H : ℂ)) atTop (𝓝 A) := by
    rcases lt_or_gt_of_ne hne with hsmall | hlarge
    · obtain ⟨A,hA⟩ := zero_phase_limit x⁻¹ ((one_lt_inv₀ hx).mpr hsmall)
      refine ⟨conj A, ((continuous_conj.tendsto A).comp hA).congr' ?_⟩
      refine Eventually.of_forall fun H => ?_
      change conj (cutoffPhaseSum cut weight ordinate x⁻¹ H / (H : ℂ)) = _
      rw [map_div₀, conj_ofReal, ← cutoffPhaseSum_inv]
    · exact zero_phase_limit x hlarge
  refine ⟨‖A‖ + 1, ?_⟩
  have hnear : Set.Iio (‖A‖ + 1) ∈ 𝓝 ‖A‖ := Iio_mem_nhds (by linarith)
  exact (hA.norm.eventually hnear).mono fun _ h => (Set.mem_Iio.mp h).le

private theorem zero_count_eventually_positive :
    ∀ᶠ H : ℝ in atTop, (∑ j ∈ cut H, weight j) ≠ 0 :=
  eventually_weighted_count_ne_zero (by positivity) zero_count_limit

private theorem zero_height_over_count :
    Tendsto (fun H : ℝ => H / ((∑ j ∈ cut H, weight j : ℕ) : ℝ)) atTop (𝓝 0) :=
  height_over_count_tendsto_zero (by positivity) zero_count_limit

/-- The two label laws for uniform sampling of positive zeta-zero occurrences through height H. -/
theorem zeta_sameOrdinate_label_limits (b c : Fin 8) :
    Tendsto (fun H : ℝ =>
      (∑ j ∈ cut H, if phaseLabel 2 (ordinate j) = b.val ∧ phaseLabel 3 (ordinate j) = c.val
        then (weight j : ℝ≥0∞) else 0) / ((∑ j ∈ cut H, weight j : ℕ) : ℝ≥0∞)) atTop (𝓝 (1/64)) ∧
    Tendsto (fun H : ℝ =>
      (∑ j ∈ cut H, if phaseLabel 2 (ordinate j) = b.val ∧ phaseLabel 2 (ordinate j) = c.val
        then (weight j : ℝ≥0∞) else 0) / ((∑ j ∈ cut H, weight j : ℕ) : ℝ≥0∞)) atTop
      (𝓝 (if b = c then 1/8 else 0)) := by
  by_cases equal : b = c
  · subst c
    simpa only [ite_eq_left rfl] using
      sameOccurrence_label_limits zero_count_eventually_positive zero_height_over_count
        zero_mode_bound b b
  · simpa only [ite_eq_right equal] using
      sameOccurrence_label_limits zero_count_eventually_positive zero_height_over_count
        zero_mode_bound b c

/-- Complete projective endpoint operators and two reset readings have the same limiting
optimum when depth one and depth two have equal prior probabilities. The fixed reset rule
achieves the two corresponding optima at all sufficiently large heights. -/
theorem zeta_sameOrdinate_endpoint_limits :
    let w₂₃ := empiricalPairLaw cut weight ordinate 3
    let w₂ (H : ℝ) (b : Fin 8) := empiricalPairLaw cut weight ordinate 2 H (b,b)
    Tendsto (fun H => optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
      realEndpoint) atTop (𝓝 (7/8)) ∧
    Tendsto (fun H => optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
      (observeResetPair ∘ realEndpoint)) atTop (𝓝 (7/8)) ∧
    Tendsto (fun H => optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H))
      (fun i => realEndpoint (i,i))) atTop (𝓝 (3/4)) ∧
    Tendsto (fun H => optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H))
      (fun i => observeResetPair (realEndpoint (i,i)))) atTop (𝓝 (3/4)) ∧
    Tendsto (fun H => successProbability (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
      (observeResetPair ∘ realEndpoint) decodeResetPair) atTop (𝓝 (7/8)) ∧
    Tendsto (fun H => successProbability (sideOnce (w₂ H)) (sideTwice (w₂ H))
      (fun i => observeResetPair (realEndpoint (i,i))) decodeResetPair) atTop (𝓝 (3/4)) ∧
    (∀ᶠ H in atTop,
      optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H)) realEndpoint =
        successProbability (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
          (observeResetPair ∘ realEndpoint) decodeResetPair ∧
      optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H)) (observeResetPair ∘ realEndpoint) =
        successProbability (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
          (observeResetPair ∘ realEndpoint) decodeResetPair ∧
      optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H)) (fun i => realEndpoint (i,i)) =
        successProbability (sideOnce (w₂ H)) (sideTwice (w₂ H))
          (fun i => observeResetPair (realEndpoint (i,i))) decodeResetPair ∧
      optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H))
          (fun i => observeResetPair (realEndpoint (i,i))) =
        successProbability (sideOnce (w₂ H)) (sideTwice (w₂ H))
          (fun i => observeResetPair (realEndpoint (i,i))) decodeResetPair) :=
  sameOrdinate_endpoint_limits zero_count_eventually_positive zero_height_over_count zero_mode_bound

end D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint
