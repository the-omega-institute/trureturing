/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/FullCommonOptimum
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact depth optimum for one probe that normalizes the full Hurwitz side group. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.IdentityReadout
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations

/-!
Omega original.

A single input whose conjugation preserves all twelve side classes has the
same likelihoods as the identity input after changing the observation frame.
-/

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.IdentityReadout
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations (rightFrame)

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullCommonOptimum

/-- A probe with all twelve common side labels has one-reading optimum L at every depth. -/
theorem word_full_common_single_optimum {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hs : (commonGroup q).card = 12) (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let L := 1/2+p*(2-3*p)/4
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify q)) D ≤ L) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify q)) D = L := by
  obtain ⟨f, preserves, relabel⟩ := full_common_relabel hq hs
  let pairs : (Side × Side) ≃ (Side × Side) := (Equiv.refl Side).prodCongr f
  let embed := realReadoutInclusion
  let unembed := Function.invFun embed
  have unembed_embed (o : ProjectiveReadout ℚ) : unembed (embed o) = o :=
    Function.leftInverse_invFun embed.injective o
  have hLaw (k : ℕ) (p : Side × Side) :
      independentLaw (sideLawAfterMore k) (pairs p) = independentLaw (sideLawAfterMore k) p := by
    change sideLawAfterMore k p.1 * sideLawAfterMore k (f p.2) = _
    rw [preserves]
    rfl
  have endpoint (p : Side × Side) :
      rationalEndpoint p q = rightFrame q (rationalEndpoint (pairs p) 1) := by
    apply Quotient.sound (s := signSetoid ℚ)
    change probeOutput q p = probeOutput 1 (p.1, f p.2) * q ∨
      probeOutput q p = -(probeOutput 1 (p.1, f p.2) * q)
    exact of_decide_eq_true (relabel p)
  have frame_cancel (o : ProjectiveReadout ℚ) : rightFrame q⁻¹ (rightFrame q o) = o := by
    refine Quotient.inductionOn o ?_
    intro x
    change signQuotient (x*q*q⁻¹) = signQuotient x
    rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]
  have transfer (D E : ProjectiveReadout ℝ → Bool)
      (aligned : ∀ o, D (embed (rightFrame q o)) = E (embed o)) :
      wordSuccess n (fun o => o (realify q)) D =
        wordSuccess n (fun o => o (realify 1)) E := by
    rw [wordSuccess_eq_classified, wordSuccess_eq_classified]
    change successProbability (independentLaw (sideLawAfterMore 0))
      (independentLaw (sideLawAfterMore (n+1))) (fun p => realEndpoint p (realify q)) D =
      successProbability (independentLaw (sideLawAfterMore 0))
        (independentLaw (sideLawAfterMore (n+1))) (fun p => realEndpoint p (realify 1)) E
    unfold successProbability
    apply congrArg (fun x : ℝ => x / 2)
    let weight (p : Side × Side) := if E (realEndpoint p (realify 1)) then
      independentLaw (sideLawAfterMore (n+1)) p else independentLaw (sideLawAfterMore 0) p
    calc
      _ = ∑ p, weight (pairs p) := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [weight, hLaw, realEndpoint_on_rational, endpoint p]
        rw [aligned]
      _ = ∑ p, weight p := pairs.sum_comp weight
  obtain ⟨upper, E, attains⟩ := shared_word_identity_optimum n
  refine ⟨fun D => ?_, ?_⟩
  · let E' (o : ProjectiveReadout ℝ) := D (embed (rightFrame q (unembed o)))
    have h := transfer D E' (fun o => by simp only [E', unembed_embed])
    exact h.trans_le (upper E')
  · let D (o : ProjectiveReadout ℝ) := E (embed (rightFrame q⁻¹ (unembed o)))
    refine ⟨D, (transfer D E ?_).trans attains⟩
    intro o
    simp only [D, unembed_embed, frame_cancel]

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullCommonOptimum
