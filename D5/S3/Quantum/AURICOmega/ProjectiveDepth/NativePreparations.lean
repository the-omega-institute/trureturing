/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativePreparations
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalize a native preparation and add any axial probe to attain the endpoint optimum. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum

/-!
Omega original.

A change of frame makes the first native input the identity. Conjugating the
right label permutes its residue fibers. Any relative half turn distinguishes
the same part of the deep law as the two preparations in the original frame.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations

/-- Equality up to sign is preserved when multiplying on either side. -/
private theorem projective_mul_transport {q q' : ℍ[ℚ]} (a b : ℍ[ℚ])
    (h : sameProjectiveClass q q') : sameProjectiveClass (a*q*b) (a*q'*b) := by
  apply decide_eq_true
  rcases of_decide_eq_true h with h | h
  · exact Or.inl (congrArg (fun q => a*q*b) h)
  · exact Or.inr (by rw [h]; simp)

private def probeOutput (q : ℍ[ℚ]) (p : Side × Side) : ℍ[ℚ] :=
  twoSided (projectiveHurwitz p.1) (projectiveHurwitz p.2) q

private def conjugateLabelMatches (base right label : Side) : Bool :=
  sameProjectiveClass (twoSided (projectiveHurwitz base) (projectiveHurwitz base)
    (projectiveHurwitz right)) (projectiveHurwitz label)

private theorem conjugateLabel_fiber : ∀ (p : Side × Side),
    (univ.filter (fun label : Side => conjugateLabelMatches p.1 p.2 label)).card = 1 := by
  decide +kernel

private theorem conjugateLabel_transpose_fiber : ∀ (p : Side × Side),
    (univ.filter (fun right : Side => conjugateLabelMatches p.1 right p.2)).card = 1 := by
  decide +kernel

private theorem conjugateLabel_preserves_residue : ∀ (p : Side × Side) (label : Side),
    conjugateLabelMatches p.1 p.2 label → rotationResidue label = rotationResidue p.2 := by
  decide +kernel

private theorem conjugateLabel_unique (base right : Side) :
    ∃! label : Side, conjugateLabelMatches base right label := by
  simpa only [mem_filter,Finset.mem_univ,true_and] using
    card_eq_one_iff_existsUnique.mp (conjugateLabel_fiber (base,right))

private theorem conjugateLabel_transpose_unique (base label : Side) :
    ∃! right : Side, conjugateLabelMatches base right label := by
  simpa only [mem_filter,Finset.mem_univ,true_and] using
    card_eq_one_iff_existsUnique.mp (conjugateLabel_transpose_fiber (base,label))

/-- Conjugation by the first native preparation permutes the right labels. -/
noncomputable def conjugateLabel (base : Side) : Side ≃ Side where
  toFun right := Classical.choose (conjugateLabel_unique base right)
  invFun label := Classical.choose (conjugateLabel_transpose_unique base label)
  left_inv right := by
    let label := Classical.choose (conjugateLabel_unique base right)
    exact ((Classical.choose_spec (conjugateLabel_transpose_unique base label)).2 right
      (Classical.choose_spec (conjugateLabel_unique base right)).1).symm
  right_inv label := by
    let right := Classical.choose (conjugateLabel_transpose_unique base label)
    exact ((Classical.choose_spec (conjugateLabel_unique base right)).2 label
      (Classical.choose_spec (conjugateLabel_transpose_unique base label)).1).symm

private theorem conjugateLabel_matches (base right : Side) :
    conjugateLabelMatches base right (conjugateLabel base right) :=
  (Classical.choose_spec (conjugateLabel_unique base right)).1

/-- The native change of frame preserves each right residue and hence every depth law. -/
theorem conjugateLabel_residue (base right : Side) :
    rotationResidue (conjugateLabel base right) = rotationResidue right :=
  conjugateLabel_preserves_residue (base,right) _ (conjugateLabel_matches base right)

private theorem rep_mul_star : ∀ s : Side, projectiveHurwitz s * star (projectiveHurwitz s) = 1 := by
  decide +kernel

private theorem rep_star_mul : ∀ s : Side, star (projectiveHurwitz s) * projectiveHurwitz s = 1 := by
  decide +kernel

/-- Right multiplication of the measured endpoint by the inverse first preparation changes the
right label by conjugation and replaces the arbitrary preparation by its relative quaternion. -/
theorem normalize_native_endpoint (base : Side) (q : ℍ[ℚ]) (p : Side × Side) :
    sameProjectiveClass (probeOutput q p * star (projectiveHurwitz base))
      (probeOutput (q * star (projectiveHurwitz base))
        (p.1,conjugateLabel base p.2)) := by
  let u := projectiveHurwitz base
  let a := projectiveHurwitz p.1
  let b := projectiveHurwitz p.2
  let c := projectiveHurwitz (conjugateLabel base p.2)
  change sameProjectiveClass (a*q*star b*star u) (a*(q*star u)*star c)
  have hu : star u * u = 1 := rep_star_mul base
  have hconj : sameProjectiveClass (u*b*star u) c := conjugateLabel_matches base p.2
  have hstar : sameProjectiveClass (u*star b*star u) (star c) := by
    change decide ((u*star b*star u) = star c ∨ (u*star b*star u) = -(star c)) = true
    apply decide_eq_true
    rcases of_decide_eq_true hconj with h | h
    · exact Or.inl (by simpa only [star_mul,star_star,mul_assoc] using congrArg star h)
    · exact Or.inr (by simpa only [star_mul,star_star,star_neg,mul_assoc] using congrArg star h)
  have h := projective_mul_transport (a*(q*star u)) 1 hstar
  rw [mul_one,mul_one] at h
  convert h using 2
  calc
    a*q*star b*star u = a*q*(star u*u)*star b*star u := by rw [hu,mul_one]
    _ = _ := by simp only [mul_assoc]

/-- In particular, the first native preparation becomes the identity in the measured frame. -/
theorem normalize_native_first (base : Side) (p : Side × Side) :
    sameProjectiveClass (probeOutput (projectiveHurwitz base) p * star (projectiveHurwitz base))
      (probeOutput 1 (p.1,conjugateLabel base p.2)) := by
  simpa only [rep_mul_star] using normalize_native_endpoint base (projectiveHurwitz base) p

private theorem conjugateLabel_isAxisClass (base j : Side) :
    isAxisClass (conjugateLabel base j) = isAxisClass j := by
  apply Bool.eq_iff_iff.mpr
  have h : ∀ s : Side, rotationResidue s = 0 ↔ isAxisClass s = true := by
    decide +kernel
  simpa only [← h] using congrArg (· = (0 : ZMod 3)) (conjugateLabel_residue base j) |>.to_iff

private def routeChange (base : Side) : (Side × Side) ≃ (Side × Side) :=
  (Equiv.refl Side).prodCongr (conjugateLabel base)

private theorem conjugateLabel_law (n : ℕ) (base j : Side) :
    sideLawAfterMore n (conjugateLabel base j) = sideLawAfterMore n j := by
  rw [sideLawAfterMore_by_axis, sideLawAfterMore_by_axis, conjugateLabel_isAxisClass]

private theorem routeChange_law (n : ℕ) (base : Side) (p : Side × Side) :
    independentLaw (sideLawAfterMore n) (routeChange base p) = independentLaw (sideLawAfterMore n) p := by
  change sideLawAfterMore n p.1 * sideLawAfterMore n (conjugateLabel base p.2) = _
  rw [conjugateLabel_law]
  rfl

/-- Right multiplication changes the frame of a signed projective endpoint. -/
def rightFrame (u : ℍ[ℚ]) (out : (ProjectiveReadout ℚ)) : (ProjectiveReadout ℚ) :=
  Quotient.map (· * u) (by
    rintro a b (h | h)
    · exact Or.inl (congrArg (· * u) h)
    · exact Or.inr (by rw [h,neg_mul])) out

def nativePair (q₁ q₂ : ℍ[ℚ]) (p : Side × Side) : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ) :=
  (rationalEndpoint p q₁,rationalEndpoint p q₂)

def nativePairFrame (u : ℍ[ℚ]) (o : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ)) :
    (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ) := (rightFrame u o.1,rightFrame u o.2)

private theorem signQuotient_eq {a b : ℍ[ℚ]} (h : sameProjectiveClass a b) :
    signQuotient a = signQuotient b :=
  Quotient.sound (s := signSetoid ℚ) (show a = b ∨ a = -b from of_decide_eq_true h)

private theorem normalize_native_pair (base : Side) (q : ℍ[ℚ]) (p : Side × Side) :
    nativePairFrame (star (projectiveHurwitz base)) (nativePair (projectiveHurwitz base) q p) =
      nativePair 1 (q * star (projectiveHurwitz base)) (routeChange base p) := by
  apply Prod.ext
  · exact signQuotient_eq (normalize_native_first base p)
  · exact signQuotient_eq (normalize_native_endpoint base q p)

/-- Any decision on normalized readings has the same success after the first native preparation
is changed, with the second input retained relative to it. -/
theorem native_pair_success_normalized (n : ℕ) (base : Side) (q : ℍ[ℚ])
    (decision : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ) → Bool) :
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (nativePair (projectiveHurwitz base) q) (decision ∘ nativePairFrame (star (projectiveHurwitz base))) =
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (nativePair 1 (q * star (projectiveHurwitz base))) decision := by
  change successProbability (independentLaw (sideLawAfterMore 0)) (independentLaw (sideLawAfterMore n))
      (nativePair (projectiveHurwitz base) q) _ =
    successProbability (independentLaw (sideLawAfterMore 0)) (independentLaw (sideLawAfterMore n))
      (nativePair 1 _) decision
  unfold successProbability
  congr 1
  let summand (p : Side × Side) :=
    if decision (nativePair 1 (q * star (projectiveHurwitz base)) p) then independentLaw (sideLawAfterMore n) p
    else independentLaw (sideLawAfterMore 0) p
  calc
    _ = ∑ p, summand (routeChange base p) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Function.comp_apply,normalize_native_pair,summand,routeChange_law]
    _ = ∑ p, summand p := (routeChange base).sum_comp summand

private def axisProbe (j : Fin 3) : ℍ[ℚ] := projectiveHurwitz (.inl j.succ)

private def axisComparison (x u v : ℍ[ℚ]) : Bool :=
  sameProjectiveClass (star u * v) x || sameProjectiveClass (v * star u) x

private theorem same_class_neg (u v : ℍ[ℚ]) :
    sameProjectiveClass (-u) v = sameProjectiveClass u v := by
  unfold sameProjectiveClass
  apply decide_eq_decide.mpr
  rw [neg_eq_iff_eq_neg, neg_inj, or_comm]

private theorem axisComparison_neg (x u v : ℍ[ℚ]) :
    axisComparison x (-u) v = axisComparison x u v ∧ axisComparison x u (-v) = axisComparison x u v := by
  constructor <;> simp [axisComparison,same_class_neg]

private def axisDecision (j : Fin 3) (o : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ)) : Bool :=
  Quotient.liftOn₂ o.1 o.2 (axisComparison (axisProbe j)) (by
    intro a b c d hac hbd
    change a = c ∨ a = -c at hac
    change b = d ∨ b = -d at hbd
    rcases hac with ha | ha <;> rcases hbd with hb | hb <;> rw [ha,hb]
    · exact (axisComparison_neg _ _ _).2
    · exact (axisComparison_neg _ _ _).1
    · exact (axisComparison_neg _ _ _).1.trans (axisComparison_neg _ _ _).2)

set_option maxHeartbeats 0 in
private theorem axisComparison_correct : ∀ (j : Fin 3) (p : Side × Side),
    axisComparison (axisProbe j) (probeOutput 1 p) (probeOutput (axisProbe j) p) =
      (isAxisClass p.1 || isAxisClass p.2) := by
  decide +kernel

/-- A relative preparation on any of the three projective half-turn axes attains the
full-operator success bound after every native first preparation. -/
theorem native_pair_axis_success (n : ℕ) (base : Side) (j : Fin 3) :
    let p := zeroResidueMass (n+1)
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (nativePair (projectiveHurwitz base) (axisProbe j * projectiveHurwitz base))
      (axisDecision j ∘ nativePairFrame (star (projectiveHurwitz base))) = 1 - (1-p)^2/2 := by
  have hr : axisProbe j * projectiveHurwitz base * star (projectiveHurwitz base) = axisProbe j := by
    rw [mul_assoc,rep_mul_star,mul_one]
  dsimp only
  rw [native_pair_success_normalized,hr]
  have href := (independent_general_depth_success n realEndpoint
    decodeFullRealEndpoint).2.1
  rw [← href]
  unfold successProbability
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have h₁ : axisDecision j (nativePair 1 (axisProbe j) p) = (isAxisClass p.1 || isAxisClass p.2) :=
    axisComparison_correct j p
  have h₂ : decodeFullRealEndpoint (realEndpoint p) =
      (isAxisClass p.1 || isAxisClass p.2) :=
    decodeFullRealEndpoint_eq p
  rw [h₁,h₂]

/-- Only the two real projective outputs enter the decision. -/
def realPairReadout (q₁ q₂ : ℍ[ℚ]) (o : ℍ[ℝ] → ProjectiveReadout ℝ) :
    ProjectiveReadout ℝ × ProjectiveReadout ℝ :=
  (o (realify q₁),o (realify q₂))

/-- Rational paired observations are injected into real paired observations. -/
def realPairInclusion : (ProjectiveReadout ℚ × ProjectiveReadout ℚ) ↪
    (ProjectiveReadout ℝ × ProjectiveReadout ℝ) where
  toFun o := (realReadoutInclusion o.1,realReadoutInclusion o.2)
  inj' := by
    intro a b h
    exact Prod.ext
      (realReadoutInclusion.injective (congrArg Prod.fst h))
      (realReadoutInclusion.injective (congrArg Prod.snd h))

/-- Pull a decision on the two real lines back to the classified rational outputs. -/
theorem word_native_pair_success (n : ℕ) (q₁ q₂ : ℍ[ℚ])
    (D : ProjectiveReadout ℝ × ProjectiveReadout ℝ → Bool) :
    wordSuccess n (realPairReadout q₁ q₂) D =
      successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore (n+1)))
        (nativePair q₁ q₂) (D ∘ realPairInclusion) := by
  rw [wordSuccess_eq_classified]
  unfold successProbability
  simp only [Function.comp_apply,realPairReadout,nativePair,realEndpoint_on_rational]
  rfl

/-- Any of the three native relative half turns attains the full optimum
using two observations of the same actual word. -/
theorem word_native_half_turn_pair_attains (n : ℕ) (base : Side) (j : Fin 3) :
    let p := zeroResidueMass (n+2)
    ∃ D : ProjectiveReadout ℝ × ProjectiveReadout ℝ → Bool,
      wordSuccess n (realPairReadout (projectiveHurwitz base) (axisProbe j * projectiveHurwitz base)) D =
        1-(1-p)^2/2 := by
  let E := axisDecision j ∘ nativePairFrame (star (projectiveHurwitz base))
  let D := E ∘ Function.invFun realPairInclusion
  have h : D ∘ realPairInclusion = E := by
    funext o
    exact congrArg E (Function.leftInverse_invFun realPairInclusion.injective o)
  refine ⟨D,?_⟩
  rw [word_native_pair_success,h]
  exact native_pair_axis_success (n+1) base j

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations
