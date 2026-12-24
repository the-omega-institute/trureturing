/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/IdentityReadout
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact depth likelihood of one projective reading at the identity. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

/-!
Omega original.

When the input quaternion is the identity, the output is the left side times
the inverse of the right side. Its law is constant within each residue.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.IdentityReadout

/-- A pair of side classes gives the observed projective identity output. -/
def identityMatches (p : Side × Side) (j : Side) : Bool :=
  sameProjectiveClass (twoSided (projectiveHurwitz p.1) (projectiveHurwitz p.2) 1)
    (projectiveHurwitz j)

/-- Every actual identity endpoint has a unique representative. -/
theorem identity_class_unique : ∀ p : Side × Side, ∃! j : Side, identityMatches p j := by
  have h : ∀ p : Side × Side, (univ.filter (fun j : Side => identityMatches p j)).card = 1 := by
    decide +kernel
  intro p
  simpa only [mem_filter, Finset.mem_univ, true_and] using card_eq_one_iff_existsUnique.mp (h p)

/-- For fixed input residues, the identity readout has four pairs over each compatible output. -/
theorem identityFiberCount : ∀ (j : Side) (x y : ZMod 3),
    (univ.filter (fun p : Side × Side => rotationResidue p.1 = x ∧
      rotationResidue p.2 = y ∧ identityMatches p j)).card =
      if x-y = rotationResidue j then 4 else 0 := by
  decide +kernel

/-- Distribution of the single identity endpoint for two independent side laws. -/
def identityLaw (s : Side → ℝ) (j : Side) : ℝ :=
  ∑ p : Side × Side, if identityMatches p j then s p.1 * s p.2 else 0

private def pairResidue (p : Side × Side) : ZMod 3 × ZMod 3 :=
  (rotationResidue p.1, rotationResidue p.2)

private theorem identityLaw_by_residue (f : ZMod 3 → ℝ) (j : Side) :
    identityLaw (f ∘ rotationResidue) j =
      ∑ xy : ZMod 3 × ZMod 3, if xy.1 - xy.2 = rotationResidue j
        then 4 * (f xy.1 * f xy.2) else 0 := by
  classical
  unfold identityLaw
  simp only [Function.comp_apply]
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise _ pairResidue]
  apply Finset.sum_congr rfl
  intro xy _
  let bucket := (univ.filter (fun p : Side × Side => identityMatches p j)).filter
    (fun p => pairResidue p = xy)
  have hb : bucket = univ.filter (fun p : Side × Side => rotationResidue p.1 = xy.1 ∧
      rotationResidue p.2 = xy.2 ∧ identityMatches p j) := by
    ext p
    simp only [bucket, mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h,he⟩
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he,h⟩
    · rintro ⟨h₁,h₂,h⟩
      exact ⟨h,Prod.ext h₁ h₂⟩
  have hw : ∑ p ∈ bucket, f (rotationResidue p.1) * f (rotationResidue p.2) =
      ∑ _p ∈ bucket, f xy.1 * f xy.2 := by
    apply Finset.sum_congr rfl
    intro p hp
    have he : pairResidue p = xy := (mem_filter.mp hp).2
    rw [← congrArg Prod.fst he, ← congrArg Prod.snd he]
    rfl
  change (∑ p ∈ bucket, f (rotationResidue p.1) * f (rotationResidue p.2)) = _
  rw [hw, Finset.sum_const, hb, identityFiberCount]
  split_ifs <;> simp [nsmul_eq_mul]

private def sameResidueMass (p : ℝ) : ℝ := p^2+(1-p)^2/2

private theorem reducedResidueSum (p : ℝ) (z : ZMod 3) :
    (∑ xy : ZMod 3 × ZMod 3, if xy.1 - xy.2 = z
      then 4 * (residueWeight p xy.1 * residueWeight p xy.2) else 0) =
      if z = 0 then sameResidueMass p / 4 else (1-sameResidueMass p)/8 := by
  have hz : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide +kernel
  have hZ : (univ : Finset (ZMod 3)) = {0,1,2} := by decide +kernel
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h01s : (0-1 : ZMod 3) = 2 := by decide
  have h02s : (0-2 : ZMod 3) = 1 := by decide
  have h12s : (1-2 : ZMod 3) = 2 := by decide
  have h21s : (2-1 : ZMod 3) = 1 := by decide
  rw [Fintype.sum_prod_type]
  simp only [hZ, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    h01,h02,h12,or_self,not_false_eq_true]
  rcases hz z with h | h | h <;> rw [h] <;>
    simp [sameResidueMass,residueWeight,h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12,
      h01s,h02s,h12s,h21s] <;> ring

theorem identityLaw_depth (n : ℕ) (j : Side) :
    identityLaw (sideLawAfterMore n) j =
      if rotationResidue j = 0 then sameResidueMass (zeroResidueMass (n+1))/4
      else (1-sameResidueMass (zeroResidueMass (n+1)))/8 := by
  rw [show sideLawAfterMore n = residueWeight (zeroResidueMass (n+1)) ∘ rotationResidue from
      funext (sideLawAfterMore_formula n), identityLaw_by_residue, reducedResidueSum]

private theorem rotationResidue_zero : ∀ j : Side, rotationResidue j = 0 ↔ isAxisClass j = true := by
  decide +kernel

private theorem identityLaw_shape (n : ℕ) (j : Side) :
    let p := zeroResidueMass (n+1)
    let e := p^2 + (1-p)^2/2
    identityLaw (sideLawAfterMore n) j = if isAxisClass j then e/4 else (1-e)/8 := by
  simp only [identityLaw_depth,rotationResidue_zero]
  rfl

private theorem identityLaw_one (j : Side) :
    identityLaw oneStepSideLaw j = if isAxisClass j then 1/8 else 1/16 := by
  change identityLaw (sideLawAfterMore 0) j = _
  rw [identityLaw_shape]
  norm_num [zeroResidueMass]

private def identityDecision (j : Side) : Bool := !isAxisClass j

/-- The optimal single identity readout has success 1/2 + p(2-3p)/4. -/
theorem identity_general_depth_success {β : Type*} (n : ℕ) (observe : Side → β) (decision : β → Bool) :
    let p := zeroResidueMass (n+1)
    let L := 1/2 + p*(2-3*p)/4
    successProbability (identityLaw oneStepSideLaw) (identityLaw (sideLawAfterMore n)) observe decision ≤ L ∧
    successProbability (identityLaw oneStepSideLaw) (identityLaw (sideLawAfterMore n)) id identityDecision = L := by
  let p := zeroResidueMass (n+1)
  let e := p^2+(1-p)^2/2
  have hp : 0 ≤ p := (zeroResidueMass_unitInterval (n+1)).1
  have hp' : p ≤ 1/2 := zeroResidueMass_succ_bounds n
  have he : e ≤ 1/2 := by
    have hh := mul_nonneg hp (show 0 ≤ 2-3*p by linarith)
    dsimp only [e]
    nlinarith only [hh]
  let short := identityLaw oneStepSideLaw
  let long := identityLaw (sideLawAfterMore n)
  let best (j : Side) := if isAxisClass j then short j else long j
  have hbound (j : Side) : (if decision (observe j) then long j else short j) ≤ best j := by
    cases haxis : isAxisClass j <;> cases hdec : decision (observe j) <;>
      simp only [haxis, best, Bool.false_eq_true, ite_true, ite_false,le_refl]
    · have hs : short j = 1/16 := by rw [show short j = identityLaw _ j from rfl, identityLaw_one, haxis]; rfl
      have hl : long j = (1-e)/8 := by rw [show long j = identityLaw _ j from rfl, identityLaw_shape, haxis]; rfl
      rw [hs,hl]
      linarith only [he]
    · have hs : short j = 1/8 := by rw [show short j = identityLaw _ j from rfl, identityLaw_one, haxis]; rfl
      have hl : long j = e/4 := by rw [show long j = identityLaw _ j from rfl, identityLaw_shape, haxis]; rfl
      rw [hs,hl]
      linarith only [he]
  have hMass : (∑ j : Side, best j) / 2 = 1/2+p*(2-3*p)/4 := by
    have hb (j : Side) : best j = if isAxisClass j then 1/8 else (1-e)/8 := by
      unfold best short long
      rw [identityLaw_one,identityLaw_shape]
      split_ifs <;> rfl
    simp only [hb,Fintype.sum_sum_type,isAxisClass,ite_true,Bool.false_eq_true,ite_false,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [e]
    push_cast
    ring
  change successProbability short long observe decision ≤ _ ∧ successProbability short long id identityDecision = _
  rw [← hMass]
  constructor
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hbound j) (by norm_num)
  · unfold successProbability
    rfl

private def identityClass (p : Side × Side) : Side :=
  Classical.choose (identity_class_unique p).exists

private theorem identityClass_iff (p : Side × Side) (j : Side) :
    identityClass p = j ↔ identityMatches p j := by
  have h : identityMatches p (identityClass p) := Classical.choose_spec (identity_class_unique p).exists
  exact ⟨fun hj => hj ▸ h, (identity_class_unique p).unique h⟩

private def realSideReadout (j : Side) : ProjectiveReadout ℝ :=
  realReadoutInclusion (signQuotient (projectiveHurwitz j))

private theorem realSideReadout_injective : Function.Injective realSideReadout := by
  have distinguish : ∀ a b : Side,
      sameProjectiveClass (projectiveHurwitz a) (projectiveHurwitz b) → a = b := by
    decide +kernel
  intro a b he
  have hr := realReadoutInclusion.injective he
  have hp : projectiveHurwitz a = projectiveHurwitz b ∨
      projectiveHurwitz a = -projectiveHurwitz b := Quotient.exact hr
  exact distinguish a b (decide_eq_true hp)

private theorem identity_readout_class (p : Side × Side) :
    realEndpoint p (realify 1) = realSideReadout (identityClass p) := by
  rw [realEndpoint_on_rational]
  apply congrArg realReadoutInclusion
  apply Quotient.sound (s := signSetoid ℚ)
  change twoSided (projectiveHurwitz p.1) (projectiveHurwitz p.2) 1 =
      projectiveHurwitz (identityClass p) ∨
    twoSided (projectiveHurwitz p.1) (projectiveHurwitz p.2) 1 =
      -projectiveHurwitz (identityClass p)
  exact of_decide_eq_true ((identityClass_iff p (identityClass p)).mp rfl)

private theorem success_identity_readout (n : ℕ) (D : ProjectiveReadout ℝ → Bool) :
    wordSuccess n (fun o => o (realify 1)) D =
      successProbability (identityLaw oneStepSideLaw) (identityLaw (sideLawAfterMore (n+1)))
        realSideReadout D := by
  classical
  rw [wordSuccess_eq_classified]
  unfold successProbability
  simp only [Function.comp_apply,identity_readout_class]
  rw [← Finset.sum_fiberwise (univ : Finset (Side × Side)) identityClass]
  congr 1
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ p ∈ univ.filter (fun p : Side × Side => identityClass p = j),
        if D (realSideReadout j) then independentLaw (sideLawAfterMore (n+1)) p
        else independentLaw oneStepSideLaw p := by
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = _ := by
      by_cases h : D (realSideReadout j) = true <;>
        simp only [h,ite_true,ite_false,Bool.false_eq_true,identityLaw,← sum_filter,independentLaw,identityClass_iff]

/-- One real projective reading at the identity has the exact depth optimum L. -/
theorem shared_word_identity_optimum (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let L := 1/2+p*(2-3*p)/4
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify 1)) D ≤ L) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o (realify 1)) D = L := by
  constructor
  · intro D
    rw [success_identity_readout]
    exact (identity_general_depth_success (n+1) realSideReadout D).1
  · let D : ProjectiveReadout ℝ → Bool :=
      identityDecision ∘ Function.invFun realSideReadout
    refine ⟨D,?_⟩
    rw [success_identity_readout]
    have hD (j : Side) : D (realSideReadout j) = identityDecision j := by
      exact congrArg identityDecision (Function.leftInverse_invFun realSideReadout_injective j)
    simpa only [successProbability,hD,id_eq] using
      (identity_general_depth_success (n+1) id identityDecision).2

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.IdentityReadout
