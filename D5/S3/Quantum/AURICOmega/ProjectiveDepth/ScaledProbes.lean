/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/ScaledProbes
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonzero scaling of a quaternion preparation preserves depth inference. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

/-!
Omega original.

The physically observed line is unchanged by scaling a nonzero probe.
An explicit rescaling of the signed representatives transports every decision and its success.
-/

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.ScaledProbes

private def rescale (c : ℝ) : ProjectiveReadout ℝ → ProjectiveReadout ℝ :=
  Quotient.map (c • ·) (by
    intro a b hab
    change a = b ∨ a = -b at hab
    change c • a = c • b ∨ c • a = -(c • b)
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (smul_neg _ _))

private theorem rescale_word (c : ℝ) (q : ℍ[ℝ]) (n : ℕ) (w : Word n × Word n) :
    wordEndpoint n w (c • q) = rescale c (wordEndpoint n w q) := by
  unfold wordEndpoint wordOutput
  change signQuotient (_ * (c • q) * _) = signQuotient (c • (_ * q * _))
  congr 1
  simp

private theorem rescale_left_inverse {c : ℝ} (hc : c ≠ 0) :
    Function.LeftInverse (rescale c⁻¹) (rescale c) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro q
  change signQuotient (c⁻¹ • (c • q)) = signQuotient q
  rw [smul_smul,inv_mul_cancel₀ hc,one_smul]

/-- Every decision on the scaled output has exactly its corresponding success on the unscaled output. -/
theorem word_probe_success_scaled (n : ℕ) (q : ℍ[ℝ]) (c : ℝ)
    (D : ProjectiveReadout ℝ → Bool) :
    wordSuccess n (fun o => o (c • q)) D =
      wordSuccess n (fun o => o q) (D ∘ rescale c) := by
  unfold wordSuccess
  simp only [Function.comp_apply,rescale_word]

/-- Every decision on an unscaled probe has a decision of the same success on a nonzero scaling. -/
theorem word_probe_success_unscaled (n : ℕ) (q : ℍ[ℝ]) {c : ℝ} (hc : c ≠ 0)
    (D : ProjectiveReadout ℝ → Bool) :
    wordSuccess n (fun o => o (c • q)) (D ∘ rescale c⁻¹) =
      wordSuccess n (fun o => o q) D := by
  rw [word_probe_success_scaled]
  have h : (D ∘ rescale c⁻¹) ∘ rescale c = D := by
    funext x
    exact congrArg D (rescale_left_inverse hc x)
  rw [h]

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.ScaledProbes
