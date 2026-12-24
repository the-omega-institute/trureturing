/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/SmallCommonOptimum
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One projective readout attains the full depth optimum for small common groups. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum

/-!
Omega original.

When the common subgroup has order one or two, the two endpoint residues
are constant over each physical output fiber.
-/

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.SmallCommonOptimum

private theorem axis_iff_zero_residue : ∀ s : Side, isAxisClass s = true ↔ rotationResidue s = 0 := by
  decide +kernel

private def oneProbe (q : ℍ[ℚ]) (p : Side × Side) : (ProjectiveReadout ℚ) :=
  rationalEndpoint p q

private def decideSmallCommonProbe (q : ℍ[ℚ]) (o : (ProjectiveReadout ℚ)) : Bool := by
  classical
  exact decide (∃ p : Side × Side, oneProbe q p = o ∧ (isAxisClass p.1 || isAxisClass p.2) = true)

private theorem decideSmallCommonProbe_eq {q : ℍ[ℚ]} (hq : q ≠ 0) (hs : (commonGroup q).card ≤ 2)
    (p : Side × Side) : decideSmallCommonProbe q (oneProbe q p) = (isAxisClass p.1 || isAxisClass p.2) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [decideSmallCommonProbe,decide_eq_true_eq,Bool.or_eq_true,axis_iff_zero_residue]
  constructor
  · rintro ⟨p',he,hp'⟩
    have hsign : probeOutput q p' = probeOutput q p ∨ probeOutput q p' = -probeOutput q p :=
      Quotient.exact he
    have h : sameProjectiveClass (probeOutput q p') (probeOutput q p) := decide_eq_true hsign
    obtain ⟨hl,hr⟩ := small_common_probe_fiber_residues hq hs h
    simpa only [hl,hr] using hp'
  · exact fun h => ⟨p,rfl,h⟩

/-- A nonzero probe with common group of order at most two attains the complete-operator optimum
using one full projective readout. -/
theorem small_common_single_probe_success {q : ℍ[ℚ]} (hq : q ≠ 0) (hs : (commonGroup q).card ≤ 2)
    (n : ℕ) (decision : (ProjectiveReadout ℚ) → Bool) :
    let p := zeroResidueMass (n+1)
    let U := 1-(1-p)^2/2
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (oneProbe q) decision ≤ U ∧
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (oneProbe q) (decideSmallCommonProbe q) = U := by
  refine ⟨(independent_general_depth_success n (oneProbe q) decision).1,?_⟩
  rw [← (independent_general_depth_success n realEndpoint decodeFullRealEndpoint).2.1]
  unfold successProbability
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [decideSmallCommonProbe_eq hq hs,decodeFullRealEndpoint_eq]

/-- The mathematical optimum for these probes is realized on the actual shared word. -/
theorem word_small_common_single_optimum {q : ℍ[ℚ]} (hq : q ≠ 0) (hs : (commonGroup q).card ≤ 2)
    (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let U := 1-(1-p)^2/2
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify q)) D ≤ U) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify q)) D = U := by
  have transport (D : ProjectiveReadout ℝ → Bool) :
      wordSuccess n (fun o => o (realify q)) D =
        successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore (n+1)))
          (oneProbe q) (D ∘ realReadoutInclusion) := by
    rw [wordSuccess_eq_classified]
    simp only [successProbability,Function.comp_apply,realEndpoint_on_rational,oneProbe]
    rfl
  constructor
  · intro D
    rw [transport]
    exact (small_common_single_probe_success hq hs (n+1) _).1
  · let D := decideSmallCommonProbe q ∘ Function.invFun realReadoutInclusion
    have hD : D ∘ realReadoutInclusion = decideSmallCommonProbe q := by
      funext o
      exact congrArg (decideSmallCommonProbe q) (Function.leftInverse_invFun realReadoutInclusion.injective o)
    refine ⟨D,?_⟩
    rw [transport,hD]
    exact (small_common_single_probe_success hq hs (n+1) (decideSmallCommonProbe q)).2

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.SmallCommonOptimum
