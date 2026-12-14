/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/RealSingleProbeOptimum
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact equal-prior depth discrimination with one nonzero real projective preparation. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.SmallCommonOptimum
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.OrderThreeCommonOptimum
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullCommonOptimum
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealProbeFibers
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeGroupOrder

/-!
Omega original.

A real probe has the same output fibers as a rational probe. The size of
the common side group determines the exact one-observation Bayes optimum.
-/

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.SmallCommonOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.OrderThreeCommonOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullCommonOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealProbeFibers

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum

private theorem order_three_real_observation {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hs : (commonGroup q).card = 3) (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let L := 1/2+p*(2-3*p)/4
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify q)) D ≤ L) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify q)) D = L := by
  obtain ⟨upper, best, optimal⟩ := common_order_three_single_optimal hq hs (n+1)
  have link (D : ProjectiveReadout ℝ → Bool) :
      wordSuccess n (fun o => o (realify q)) D =
        successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore (n+1)))
          (fun p => rationalEndpoint p q) (D ∘ realReadoutInclusion) := by
    rw [wordSuccess_eq_classified]
    simp only [successProbability, Function.comp_apply, realEndpoint_on_rational]
  refine ⟨fun D => (link D).trans_le (upper (D ∘ realReadoutInclusion)), ?_⟩
  let decision := best ∘ Function.invFun realReadoutInclusion
  have decision_eq : decision ∘ realReadoutInclusion = best :=
    funext fun o => congrArg best (Function.leftInverse_invFun realReadoutInclusion.injective o)
  exact ⟨decision, (link decision).trans (by rw [decision_eq]; exact optimal)⟩

private theorem word_success_of_matching {q q' : ℍ[ℝ]} (n : ℕ)
    (D E : ProjectiveReadout ℝ → Bool)
    (same : ∀ p : Side × Side, D (realEndpoint p q) = E (realEndpoint p q')) :
    wordSuccess n (fun o => o q) D = wordSuccess n (fun o => o q') E := by
  rw [wordSuccess_eq_classified, wordSuccess_eq_classified]
  simp only [successProbability, Function.comp_apply, same]

/-- For any nonzero real preparation, the common group has order 1, 2, 3 or
12. An explicit observation has an attained equal-prior optimum at every depth. -/
theorem word_real_single_probe_optimum {q : ℍ[ℝ]} (hq : q ≠ 0) (n : ℕ) :
    let size := (realCommonGroup q).card
    let p := zeroResidueMass (n+2)
    let value := if size ≤ 2 then 1-(1-p)^2/2 else 1/2+p*(2-3*p)/4
    (size = 1 ∨ size = 2 ∨ size = 3 ∨ size = 12) ∧
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o q) D ≤ value) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o q) D = value := by
  obtain ⟨w, hw, same⟩ := real_probe_fibers_rational q hq
  have hgroup := common_group_of_fibers same
  dsimp only
  rw [hgroup]
  refine ⟨CommonProbeGroupOrder.commonGroup_card_cases hw, ?_⟩
  let size := (commonGroup w).card
  let p := zeroResidueMass (n+2)
  let value := if size ≤ 2 then 1-(1-p)^2/2 else 1/2+p*(2-3*p)/4
  have rational_optimum :
      (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify w)) D ≤ value) ∧
      ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify w)) D = value := by
    by_cases small : size ≤ 2
    · simpa only [value, ite_eq_left small, p] using word_small_common_single_optimum hw small n
    · have remaining : size = 3 ∨ size = 12 := by
        rcases CommonProbeGroupOrder.commonGroup_card_cases hw with h | h | h | h
        · exact (small (h.le.trans (by decide))).elim
        · exact (small h.le).elim
        · exact Or.inl h
        · exact Or.inr h
      rcases remaining with h | h
      · simpa only [value, ite_eq_right small, p] using order_three_real_observation hw h n
      · simpa only [value, ite_eq_right small, p] using word_full_common_single_optimum hw h n
  have fibers (a b : Side × Side) :
      realEndpoint a (realify w) = realEndpoint b (realify w) ↔ realEndpoint a q = realEndpoint b q := by
    rw [realEndpoint_on_rational, realEndpoint_on_rational, realReadoutInclusion.injective.eq_iff]
    exact same a b
  constructor
  · intro D
    let E := Function.extend (fun a => realEndpoint a (realify w))
      (fun a => D (realEndpoint a q)) (fun _ => false)
    have factors : (fun a => D (realEndpoint a q)).FactorsThrough (fun a => realEndpoint a (realify w)) :=
      fun a b h => congrArg D ((fibers a b).mp h)
    have equal := word_success_of_matching n D E (fun a => (factors.extend_apply (fun _ => false) a).symm)
    exact equal.trans_le (rational_optimum.1 E)
  · obtain ⟨E, attains⟩ := rational_optimum.2
    let D := Function.extend (fun a => realEndpoint a q)
      (fun a => E (realEndpoint a (realify w))) (fun _ => false)
    have factors : (fun a => E (realEndpoint a (realify w))).FactorsThrough (fun a => realEndpoint a q) :=
      fun a b h => congrArg E ((fibers a b).mpr h)
    have equal := word_success_of_matching n D E (factors.extend_apply (fun _ => false))
    exact ⟨D, equal.trans attains⟩

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum
