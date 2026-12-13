/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision
   generality: S
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equal-prior depth inference on uniform shared bilateral gate words. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
import Mathlib.Tactic.Linarith

/-!
Omega original.

The success probability is computed on the physical sampled words and then transferred
to the finite class laws. A decision can observe arbitrary functions of the common endpoint.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

section Mixture

variable {ι β : Type*} [Fintype ι]

/-- Success with equal depth priors. True is a decision for the longer route. -/
def successProbability (short long : ι → ℝ) (observation : ι → β) (decision : β → Bool) : ℝ :=
  (∑ i : ι, if decision (observation i) then long i else short i) / 2

/-- The shared mass in a mixture bounds the success of every endpoint observation. -/
theorem successProbability_le_of_mixture {short residual : ι → ℝ} {a : ℝ}
    (ha : a ≤ 1) (hshort : ∀ i, 0 ≤ short i) (hres : ∀ i, 0 ≤ residual i)
    (hsm : ∑ i : ι, short i = 1) (hrm : ∑ i : ι, residual i = 1-a)
    (observation : ι → β) (decision : β → Bool) :
    successProbability short (fun i => a * short i + residual i) observation decision ≤ 1-a/2 := by
  have hp (i : ι) : (if decision (observation i) then a * short i + residual i else short i) ≤
      short i + residual i := by
    cases h : decision (observation i)
    · simpa using (le_add_of_nonneg_right (a := short i) (hres i))
    · simpa using add_le_add_right (mul_le_of_le_one_left (hshort i) ha) (residual i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hp i)
  rw [Finset.sum_add_distrib, hsm, hrm] at hsum
  unfold successProbability
  linarith only [hsum]

/-- A readout that detects the part supported outside the single-step law attains the bound. -/
theorem successProbability_eq_of_separating_mixture {short residual : ι → ℝ} {a : ℝ}
    (hsm : ∑ i : ι, short i = 1) (hrm : ∑ i : ι, residual i = 1-a)
    (observation : ι → β) (decision : β → Bool)
    (hshort : ∀ i, decision (observation i) = true → short i = 0)
    (hres : ∀ i, decision (observation i) = false → residual i = 0) :
    successProbability short (fun i => a * short i + residual i) observation decision = 1-a/2 := by
  have hp (i : ι) : (if decision (observation i) then a * short i + residual i else short i) =
      short i + residual i := by
    cases h : decision (observation i)
    · simp [hres i h]
    · simp [hshort i h]
  unfold successProbability
  simp only [hp, Finset.sum_add_distrib, hsm, hrm]
  linarith

end Mixture

/-- The success of an endpoint decision on independently sampled left and right gate words.
True means the decision predicts the deeper word. The same word is used for all probes. -/
def wordSuccess (n : ℕ) {β : Type*} (observe : (ℍ[ℝ] → ProjectiveReadout ℝ) → β)
    (decideDepth : β → Bool) : ℝ :=
  ((∑ w : Word 0 × Word 0,
      uniformWordWeight 0 ^ 2 * if decideDepth (observe (wordEndpoint 0 w)) then 0 else 1) +
    ∑ w : Word (n+1) × Word (n+1),
      uniformWordWeight (n+1) ^ 2 * if decideDepth (observe (wordEndpoint (n+1) w)) then 1 else 0) / 2

/-- Finite class probabilities compute the exact success on the physical experiment. -/
theorem wordSuccess_eq_classified (n : ℕ) {β : Type*}
    (observe : (ℍ[ℝ] → ProjectiveReadout ℝ) → β) (decideDepth : β → Bool) :
    wordSuccess n observe decideDepth =
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore (n+1)))
      (observe ∘ realEndpoint) decideDepth := by
  unfold wordSuccess successProbability
  simp only [wordEndpoint_eq_classified, Function.comp_apply]
  rw [uniform_bilateral_word_expectation 0
      (fun p => if decideDepth (observe (realEndpoint p)) then 0 else 1),
    uniform_bilateral_word_expectation (n+1)
      (fun p => if decideDepth (observe (realEndpoint p)) then 1 else 0),
    ← Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases h : decideDepth (observe (realEndpoint p)) = true <;> simp [h,sideLawAfterMore]

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
