/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/FullEndpointOptimum
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp endpoint depth success and two preparations attaining it. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

/-!
Omega original.

A one-step endpoint is supported on two nonzero residues. At any compared depth,
the deeper law on that support is proportional to the one-step law. Two readings
of the same endpoint, at the identity and a relative half turn, detect its support.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (axisI twoSided)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum

/-- The same hidden route is read on the identity preparation and on the reset axis-I preparation. -/
private def resetReadouts (left right : Side) : ℍ[ℚ] × ℍ[ℚ] :=
  (twoSided (projectiveHurwitz left) (projectiveHurwitz right) 1,
    twoSided (projectiveHurwitz left) (projectiveHurwitz right) axisI)

/-- The decision uses only the two measured projective quaternion lines. -/
private def detectAxisSide (reading : ℍ[ℚ] × ℍ[ℚ]) : Bool :=
  sameProjectiveClass (star reading.1 * reading.2) axisI ||
    sameProjectiveClass (reading.2 * star reading.1) axisI

private theorem sameProjectiveClass_neg_left (u v : ℍ[ℚ]) :
    sameProjectiveClass (-u) v = sameProjectiveClass u v := by
  unfold sameProjectiveClass
  apply decide_eq_decide.mpr
  rw [neg_eq_iff_eq_neg, neg_inj, or_comm]

private theorem detectAxisSide_projective (u v : ℍ[ℚ]) :
    detectAxisSide (-u,v) = detectAxisSide (u,v) ∧
    detectAxisSide (u,-v) = detectAxisSide (u,v) := by
  constructor <;> simp [detectAxisSide, sameProjectiveClass_neg_left]

private theorem detectAxisSide_resetReadouts : ∀ left right : Side,
    detectAxisSide (resetReadouts left right) = (isAxisClass left || isAxisClass right) := by
  decide +kernel

private def projectiveDetector (o : ProjectiveReadout ℚ × ProjectiveReadout ℚ) : Bool :=
  Quotient.liftOn₂ o.1 o.2 (fun u v => detectAxisSide (u,v)) (by
    intro a b c d hac hbd
    change a = c ∨ a = -c at hac
    change b = d ∨ b = -d at hbd
    rcases hac with ha | ha <;> rcases hbd with hb | hb <;> rw [ha,hb]
    · exact (detectAxisSide_projective c d).2
    · exact (detectAxisSide_projective c d).1
    · exact (detectAxisSide_projective c (-d)).1.trans (detectAxisSide_projective c d).2)

private def rationalReadout : ProjectiveReadout ℝ → ProjectiveReadout ℚ :=
  Function.invFun realReadoutInclusion

private theorem rationalReadout_inclusion (q : ProjectiveReadout ℚ) :
    rationalReadout (realReadoutInclusion q) = q :=
  Function.leftInverse_invFun realReadoutInclusion.injective q

/-- Observe the projective lines of the identity and axial preparations. -/
def observeResetPair (o : ℍ[ℝ] → ProjectiveReadout ℝ) :
    ProjectiveReadout ℝ × ProjectiveReadout ℝ :=
  (o (realify 1), o (realify axisI))

/-- Classify depth using just those two lines. -/
def decodeResetPair (o : ProjectiveReadout ℝ × ProjectiveReadout ℝ) : Bool :=
  projectiveDetector (rationalReadout o.1, rationalReadout o.2)

def decodeFullRealEndpoint : (ℍ[ℝ] → ProjectiveReadout ℝ) → Bool :=
  decodeResetPair ∘ observeResetPair

theorem decodeFullRealEndpoint_eq (p : Side × Side) :
    decodeFullRealEndpoint (realEndpoint p) = (isAxisClass p.1 || isAxisClass p.2) := by
  change projectiveDetector (rationalReadout (realEndpoint p (realify 1)),
    rationalReadout (realEndpoint p (realify axisI))) = _
  rw [realEndpoint_on_rational,realEndpoint_on_rational,
    rationalReadout_inclusion,rationalReadout_inclusion]
  exact detectAxisSide_resetReadouts p.1 p.2

/-- The full endpoint optimum and its two-reset implementation at any compared depth. -/
theorem independent_general_depth_success {β : Type*} (n : ℕ)
    (observe : Side × Side → β) (decision : β → Bool) :
    let p := zeroResidueMass (n+1)
    let U := 1 - (1-p)^2/2
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      observe decision ≤ U ∧
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      realEndpoint decodeFullRealEndpoint = U ∧
    (0 < n → (successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      observe decision = U ↔ ∀ i : Side × Side,
        decision (observe i) = (isAxisClass i.1 || isAxisClass i.2))) := by
  let p := zeroResidueMass (n+1)
  let a := (1-p)^2
  let short := independentLaw oneStepSideLaw
  let long := independentLaw (sideLawAfterMore n)
  let res (i : Side × Side) := long i - a * short i
  have hP : 0 ≤ p ∧ p ≤ 1 := zeroResidueMass_unitInterval (n+1)
  have ha : a ≤ 1 := by
    dsimp [a]
    have h := mul_nonneg hP.1 (sub_nonneg.mpr hP.2)
    nlinarith only [h,hP.1]
  have hsp (j : Side) : 0 ≤ oneStepSideLaw j := by cases j <;> norm_num [oneStepSideLaw]
  have hnp : 0 ≤ p/4 := div_nonneg hP.1 (by norm_num)
  have hns : 0 ≤ (1-p)/8 := by linarith only [hP.2]
  have hr0 (i : Side × Side) : 0 ≤ res i := by
    rcases i with ⟨u,v⟩
    cases u <;> cases v <;>
      simp only [res,long,short,independentLaw,oneStepSideLaw,sideLawAfterMore_by_axis,
        isAxisClass,ite_true,Bool.false_eq_true,ite_false, mul_zero,zero_mul,sub_zero]
    · exact mul_nonneg hnp hnp
    · exact mul_nonneg hnp hns
    · exact mul_nonneg hns hnp
    · dsimp only [a,p]
      ring_nf
      norm_num
  have hsm : ∑ i : Side × Side, short i = 1 := by
    have h : ∑ j : Side, oneStepSideLaw j = 1 := sideLawAfterMore_mass 0
    simp only [short,independentLaw,Fintype.sum_prod_type,← Finset.mul_sum,h,mul_one]
  have hlm : ∑ i : Side × Side, long i = 1 := by
    simp only [long,independentLaw,Fintype.sum_prod_type,← Finset.mul_sum,sideLawAfterMore_mass,mul_one]
  have hrm : ∑ i : Side × Side, res i = 1-a := by
    simp only [res, Finset.sum_sub_distrib, ← Finset.mul_sum, hlm, hsm, mul_one]
  have hs (i : Side × Side) (hi : decodeFullRealEndpoint (realEndpoint i) = true) :
      short i = 0 := by
    rw [decodeFullRealEndpoint_eq] at hi
    rcases i with ⟨u,v⟩
    cases u <;> cases v <;> simp_all [isAxisClass,short,independentLaw,oneStepSideLaw]
  have hr (i : Side × Side) (hi : decodeFullRealEndpoint (realEndpoint i) = false) :
      res i = 0 := by
    rw [decodeFullRealEndpoint_eq] at hi
    rcases i with ⟨u,v⟩
    cases u <;> cases v <;> simp_all [isAxisClass]
    simp only [res,long,short,independentLaw,oneStepSideLaw,sideLawAfterMore_by_axis,
      isAxisClass,Bool.false_eq_true,ite_false,a,p]
    ring
  have hm : long = fun i => a * short i + res i := by
    funext i
    unfold res
    ring
  change successProbability short long observe decision ≤ 1-a/2 ∧
    successProbability short long realEndpoint decodeFullRealEndpoint = 1-a/2 ∧
      (0 < n → (successProbability short long observe decision = 1-a/2 ↔ _))
  rw [hm]
  have hs0 (i : Side × Side) : 0 ≤ short i := mul_nonneg (hsp i.1) (hsp i.2)
  have opt := successProbability_eq_iff_zero_cost ha hs0 hr0 hsm hrm observe decision
  have resetOpt := successProbability_eq_iff_zero_cost ha hs0 hr0 hsm hrm
    realEndpoint decodeFullRealEndpoint
  refine ⟨successProbability_le_of_mixture ha hs0 hr0 hsm hrm observe decision,
    resetOpt.2 ?_, ?_⟩
  · intro i
    cases h : decodeFullRealEndpoint (realEndpoint i)
    · simp only [Bool.false_eq_true, ite_false, hr i h]
    · simp only [ite_true, hs i h, mul_zero]
  · intro hn
    have ppos : 0 < p := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      dsimp only [p]
      rw [zeroResidueMass]
      linarith [zeroResidueMass_succ_bounds k]
    have ple : p ≤ 1/2 := zeroResidueMass_succ_bounds n
    have pne : zeroResidueMass (n+1) ≠ 0 := ppos.ne'
    have hmissing : 1 - zeroResidueMass (n+1) ≠ 0 := (show 0 < 1-p by linarith).ne'
    have hspos : 0 < 1-a := by
      dsimp only [a]
      nlinarith [mul_pos ppos (show 0 < 2-p by linarith)]
    change (successProbability short (fun i => a * short i + res i) observe decision = 1-a/2 ↔ _)
    rw [opt]
    apply forall_congr'
    intro i
    rcases i with ⟨u,v⟩
    cases u <;> cases v <;> cases h : decision (observe (_, _)) <;>
      simp [res,long,short,independentLaw,oneStepSideLaw,sideLawAfterMore_by_axis,
        isAxisClass, pne, hmissing, hspos.ne', a] <;>
      (dsimp only [p]; ring)

/-- Success for any observation of the actual words is at most U, and two
projective preparations of the shared word attain U for every compared depth. -/
theorem shared_word_full_endpoint_optimum {β : Type*} (n : ℕ)
    (observation : (ℍ[ℝ] → ProjectiveReadout ℝ) → β) (decision : β → Bool) :
    let p := (1+2*(-(1/2 : ℝ))^(n+2))/3
    let U := 1 - (1-p)^2/2
    wordSuccess n observation decision ≤ U ∧
    wordSuccess n observeResetPair decodeResetPair = U ∧
    (wordSuccess n observation decision = U ↔ ∀ i : Side × Side,
      decision (observation (realEndpoint i)) = (isAxisClass i.1 || isAxisClass i.2)) := by
  dsimp only
  rw [← zeroResidueMass_formula]
  change wordSuccess n observation decision ≤ _ ∧ wordSuccess n id decodeFullRealEndpoint = _ ∧ _
  simp only [wordSuccess_eq_classified, Function.id_comp]
  have h := independent_general_depth_success (n+1) (observation ∘ realEndpoint) decision
  exact ⟨h.1,h.2.1,h.2.2 (Nat.succ_pos n)⟩

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
