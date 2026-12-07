/- GID: D5/S3/Weil/ZetaExplicit/LandauFixed/HeightTransfer
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaExplicit/LandauFixed/HeightTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nearby inclusive cutoffs have a logarithmic phase-sum difference. -/

import D5.S3.Weil.ZetaExplicit.GoodHeights
import D5.S3.Weil.Mertens.Cryptids.VonMangoldtCount.Foundation
import D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder.RHHarmonicPairMoment

/-! Nearby inclusive cutoffs have a logarithmic phase-sum difference. -/

namespace D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer

open Complex Zeta23 Zeta23.Analytic
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder
open D5.S3.Weil.DirichletPolynomialMeanSquare

noncomputable def cutoffScore (rh : RiemannHypothesis) (V t : ℝ) : ℂ :=
  ∑ j ∈ positiveCutoff rh V, (zeroMult j.val : ℂ) * phase (ordinate j) t

theorem cutoffScore_sub_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V U t : ℝ}, 1 ≤ V → V ≤ U → U ≤ V + 2 →
      ‖cutoffScore rh U t - cutoffScore rh V t‖ ≤ C * Real.log (V + 9) := by
  classical
  obtain ⟨A, hA, hlocal⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  have hLC := Zeta23.Tail.LocalCount.ofWindowCount zetaZeroConfig hA hlocal
  refine ⟨6 * A, by linarith, fun {V U t} hV hVU hUV => ?_⟩
  let a : ℤ := ⌊V⌋
  let E : PositiveZetaZero ↪ zetaZeroConfig.carrier :=
    ⟨fun j => ⟨j.val, j.property.1⟩, fun p q h => Subtype.ext (congrArg (fun z : zetaZeroConfig.carrier => (z : ℂ)) h)⟩
  let band := positiveCutoff rh U \ positiveCutoff rh V
  let F := band.map E
  have hlo : (a : ℝ) ≤ V := Int.floor_le _
  have hhi : V < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have ha : 0 ≤ (a : ℝ) := by linarith
  have hwindow (z : zetaZeroConfig.carrier) (hz : z ∈ F) :
      (a : ℝ) < (z : ℂ).im ∧ (z : ℂ).im ≤ (a : ℝ) + 6 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hz
    have hm := Finset.mem_sdiff.mp hj
    have h₁ := (RHHarmonicPairMoment.cutoff_mem rh U j).mp hm.1
    have h₂ := mt (RHHarmonicPairMoment.cutoff_mem rh V j).mpr hm.2
    change (a : ℝ) < ordinate j ∧ ordinate j ≤ (a : ℝ) + 6
    exact ⟨hlo.trans_lt (lt_of_not_ge h₂), by linarith⟩
  have hmass : (∑ j ∈ band, (zeroMult j.val : ℝ)) ≤ 6 * A * Real.log (V + 9) := by
    have h := Zeta23.WeilEF.sum_mult_six_windows hLC F hwindow
    dsimp only [F] at h
    rw [Finset.sum_map, abs_of_nonneg ha] at h
    change (∑ j ∈ band, (zeroMult j.val : ℝ)) ≤ _ at h
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)
  let g (j : PositiveZetaZero) : ℂ := (zeroMult j.val : ℂ) * phase (ordinate j) t
  have hsplit : ∑ j ∈ band, g j = cutoffScore rh U t - cutoffScore rh V t :=
    eq_sub_of_add_eq (Finset.sum_sdiff (RHHarmonicPairMoment.cutoff_mono rh hVU))
  rw [← hsplit]
  refine (norm_sum_le _ _).trans ?_
  simpa [g, norm_mul, norm_phase, Complex.norm_natCast] using hmass

end D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer
