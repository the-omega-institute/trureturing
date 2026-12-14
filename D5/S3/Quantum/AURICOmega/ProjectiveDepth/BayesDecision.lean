/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision
   generality: I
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

/-- Twice the gap to the overlap bound is the sum of the costs of the decisions. -/
theorem successProbability_mixture_gap {short residual : ι → ℝ} {a : ℝ}
    (hsm : ∑ i : ι, short i = 1) (hrm : ∑ i : ι, residual i = 1-a)
    (observation : ι → β) (decision : β → Bool) :
    2 * ((1-a/2) - successProbability short (fun i => a * short i + residual i)
      observation decision) =
      ∑ i : ι, if decision (observation i) then (1-a) * short i else residual i := by
  have pointwise (i : ι) :
      short i + residual i - (if decision (observation i)
        then a * short i + residual i else short i) =
      if decision (observation i) then (1-a) * short i else residual i := by
    cases decision (observation i)
    · simp
    · simp
      ring
  simp only [successProbability, ← pointwise, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hsm, hrm]
  ring

/-- The shared mass in a mixture bounds the success of every endpoint observation. -/
theorem successProbability_le_of_mixture {short residual : ι → ℝ} {a : ℝ}
    (ha : a ≤ 1) (hshort : ∀ i, 0 ≤ short i) (hres : ∀ i, 0 ≤ residual i)
    (hsm : ∑ i : ι, short i = 1) (hrm : ∑ i : ι, residual i = 1-a)
    (observation : ι → β) (decision : β → Bool) :
    successProbability short (fun i => a * short i + residual i) observation decision ≤ 1-a/2 := by
  have hcost (i : ι) :
      0 ≤ if decision (observation i) then (1-a) * short i else residual i :=
    ite_nonneg (mul_nonneg (sub_nonneg.mpr ha) (hshort i)) (hres i)
  have hsum := Finset.sum_nonneg (s := univ) (fun i _ => hcost i)
  rw [← successProbability_mixture_gap hsm hrm observation decision] at hsum
  linarith

/-- Equality in the overlap bound occurs exactly when every decision has zero cost. -/
theorem successProbability_eq_iff_zero_cost {short residual : ι → ℝ} {a : ℝ}
    (ha : a ≤ 1) (hshort : ∀ i, 0 ≤ short i) (hres : ∀ i, 0 ≤ residual i)
    (hsm : ∑ i : ι, short i = 1) (hrm : ∑ i : ι, residual i = 1-a)
    (observation : ι → β) (decision : β → Bool) :
    successProbability short (fun i => a * short i + residual i) observation decision = 1-a/2 ↔
      ∀ i : ι, (if decision (observation i) then (1-a) * short i else residual i) = 0 := by
  have hcost (i : ι) :
      0 ≤ if decision (observation i) then (1-a) * short i else residual i :=
    ite_nonneg (mul_nonneg (sub_nonneg.mpr ha) (hshort i)) (hres i)
  rw [← show (∑ i : ι, if decision (observation i) then (1-a) * short i else residual i) = 0 ↔
      ∀ i : ι, (if decision (observation i) then (1-a) * short i else residual i) = 0 by
    simpa using
      (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hcost i))]
  rw [← successProbability_mixture_gap hsm hrm observation decision]
  constructor <;> intro h <;> linarith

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
