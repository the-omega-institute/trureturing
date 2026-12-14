/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/NormFiveOptimum
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single primitive squared-height-five preparation attains the full depth optimum. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.SmallCommonOptimum
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.ScaledProbes

/-!
Omega original.

The primitive quaternion (2,1,0,0) has two common conjugation matches.
Its fourfold scaling gives the same achievable probabilities for an integer-divisibility probe.
-/

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.SmallCommonOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.ScaledProbes

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.NormFiveOptimum

private theorem normFive_nonzero : normFiveProbe ≠ 0 := by
  intro h
  have he := congrArg (fun x : ℍ[ℚ] => x.re) h
  norm_num [normFiveProbe] at he

private theorem normFive_common_small :
    (CommonProbeFiber.commonGroup normFiveProbe).card ≤ 2 := by
  rw [normFive_common_group]

/-- The physical one-probe optimum is attained by (2,1,0,0) for every compared depth. -/
theorem norm_five_word_optimum (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let U := 1-(1-p)^2/2
    let read := fun o : ℍ[ℝ] → ProjectiveReadout ℝ => o (realify normFiveProbe)
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n read D ≤ U) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n read D = U := by
  exact word_small_common_single_optimum normFive_nonzero normFive_common_small n

/-- The fourfold integer representative attains the same optimum. -/
theorem fourfold_norm_five_word_optimum (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let U := 1-(1-p)^2/2
    let read := fun o : ℍ[ℝ] → ProjectiveReadout ℝ => o ((4 : ℝ) • realify normFiveProbe)
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n read D ≤ U) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n read D = U := by
  obtain ⟨bound,best⟩ := norm_five_word_optimum n
  constructor
  · intro D
    rw [word_probe_success_scaled]
    exact bound _
  · obtain ⟨D,hD⟩ := best
    have hc : (4 : ℝ) ≠ 0 := by norm_num
    exact ⟨_,(word_probe_success_unscaled n (realify normFiveProbe) hc D).trans hD⟩

theorem norm_five_one_versus_two :
    ∃ D : ProjectiveReadout ℝ → Bool,
      wordSuccess 0 (fun o => o ((4 : ℝ) • realify normFiveProbe)) D = 7/8 := by
  obtain ⟨D,hD⟩ := (fourfold_norm_five_word_optimum 0).2
  exact ⟨D,hD.trans (by norm_num [zeroResidueMass])⟩

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.NormFiveOptimum
