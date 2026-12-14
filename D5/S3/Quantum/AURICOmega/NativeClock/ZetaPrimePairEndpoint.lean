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

open Filter Topology
open D5.S3.Quantum.AURICOmega.NativeClock.SameOrdinateCalibration
open D5.S3.Quantum.AURICOmega.NativeClock.ProjectiveDepthTwo
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation (realEndpoint)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open scoped ENNReal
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
    simpa only [if_pos rfl] using
      sameOccurrence_label_limits (by positivity) zero_count_limit zero_phase_limit b b
  · simpa only [if_neg equal] using
      sameOccurrence_label_limits (by positivity) zero_count_limit zero_phase_limit b c

/-- Complete projective endpoint operators and two reset readings have the same limiting
optimum when depth one and depth two have equal prior probabilities. -/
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
      (fun i => observeResetPair (realEndpoint (i,i))) decodeResetPair) atTop (𝓝 (3/4)) :=
  sameOrdinate_endpoint_limits (by positivity) zero_count_limit zero_phase_limit

end D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint
