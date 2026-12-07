/- GID: D5/S3/Quantum/AURICOmega/Klein64/MarkedLiftFibers
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/MarkedLiftFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [gid:D5/S3/Quantum/AURICOmega/Klein64MarkedOrbits, gid:D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits]
   utility: none
   digest: Forgetting the two central signs has exact fibers on the marked native Klein64 orbit quotients. -/

import D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits

set_option autoImplicit false

/-! The sign-forgetful map first acts on the actual ordered gates. The verified
normal forms identify their quotients with finite class keys, so the lift sizes
can be counted after transferring the semantic map to those keys. -/

namespace D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers

open Klein64KleinLoopLifts (liftSign unit)
open Klein64MarkedOrbits (SignedOrbits)
open Klein64ProjectiveMarkedOrbits (ProjectiveOrbits)
open Klein64MarkedOrbits.NativeFrame (even odd)
open private Signed.Solution from D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits in
private abbrev SignedSolution := Signed.Solution

open private Projective.Solution from D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits in
private abbrev ProjectiveSolution := Projective.Solution

private def asProjective (s : SignedSolution) : ProjectiveSolution :=
  ⟨s.val, by
    obtain ⟨x,y,u,v,hx,hy,hu,hv,hp,law⟩ := s.property
    exact ⟨x,y,u,v,hx,hy,hu,hv,hp,false,law⟩⟩

/-- Projecting a signed orbit identifies the independent central signs of the two marked operators. -/
def forgetSigns (full : Bool) : SignedOrbits full → ProjectiveOrbits full :=
  Quot.map asProjective fun _ _ relation => by
    obtain ⟨g,hg,vertical,horizontal⟩ := relation
    exact ⟨g,hg,Or.inl vertical,Or.inl horizontal⟩

open Klein64MarkedOrbits.SignedCertificate (project)
open private SignedCertificate.throat SignedCertificate.horiz SignedCertificate.classCount
  from D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits
open private ProjectiveCertificate.coordinate ProjectiveCertificate.throat
  ProjectiveCertificate.horiz ProjectiveCertificate.classCount
  from D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits

private def projectPoint (p : Fin 84) : Fin 48 :=
  ProjectiveCertificate.coordinate
    (project (SignedCertificate.throat p)) (SignedCertificate.horiz p)

private theorem projectPoint_coordinates : ∀ p : Fin 84,
    ProjectiveCertificate.throat (projectPoint p) =
      project (SignedCertificate.throat p) ∧
    ProjectiveCertificate.horiz (projectPoint p) = SignedCertificate.horiz p := by
  decide +kernel

private def projectLabel (full : Bool) (k : Fin (SignedCertificate.classCount full) × Bool) :
    Fin (ProjectiveCertificate.classCount full) :=
  (Klein64ProjectiveMarkedOrbits.ProjectiveCertificate.certificate full).key
    (projectPoint ((Klein64MarkedOrbits.SignedCertificate.certificate full).representative k).1)

private def preimageCount (full : Bool) (k : Fin (ProjectiveCertificate.classCount full)) : Nat :=
  (Finset.univ.filter fun i => projectLabel full i = k).card

private def classesWith (full : Bool) (n : Nat) : Nat :=
  (Finset.univ.filter fun k => preimageCount full k = n).card

private theorem computedFibers (full : Bool) :
    (classesWith full 0, classesWith full 2, classesWith full 4) =
      if full then (2,2,7) else (2,2,10) := by
  cases full <;> decide +kernel

open private Signed.embed Signed.orbitEquiv Signed.normal SignedNormalForm.throatUnit
  NativeFrame.native_one from D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits
open private Projective.embed Projective.orbitEquiv Projective.normal Projective.Rel
  ProjectiveConjugacy.odd_iff ProjectiveConjugacy.even_iff ProjectiveConjugacy.SameMap
  from D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits

private theorem onNormalPairs (full : Bool) (p : Fin 84 × Bool) :
    Projective.Rel full (asProjective (Signed.embed p)) (Projective.embed (projectPoint p.1)) := by
  have coords := projectPoint_coordinates p.1
  refine ⟨1, ⟨1,1,NativeFrame.native_one,NativeFrame.native_one,Or.inl ?_⟩, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    change x = 1*x*1⁻¹
    simp
  · change ProjectiveConjugacy.SameMap
      (1 * (Signed.normal p).1 * 1⁻¹) (Projective.normal (projectPoint p.1)).1
    simp only [mul_one, inv_one, one_mul]
    change ProjectiveConjugacy.SameMap (odd 1 (SignedNormalForm.throatUnit p.1))
      (odd 1 (unit (ProjectiveCertificate.throat (projectPoint p.1))))
    rw [coords.1]
    apply (ProjectiveConjugacy.odd_iff ..).mpr
    unfold SignedNormalForm.throatUnit
    split
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · change ProjectiveConjugacy.SameMap
      (1 * (Signed.normal p).2 * 1⁻¹) (Projective.normal (projectPoint p.1)).2
    simp only [mul_one, inv_one, one_mul]
    change ProjectiveConjugacy.SameMap
      (even (unit (SignedCertificate.horiz p.1)) (liftSign p.2 (unit (SignedCertificate.horiz p.1))⁻¹))
      (even (unit (ProjectiveCertificate.horiz (projectPoint p.1)))
        (unit (ProjectiveCertificate.horiz (projectPoint p.1)))⁻¹)
    rw [coords.2]
    apply (ProjectiveConjugacy.even_iff ..).mpr
    refine ⟨p.2, ?_⟩
    cases p.2 <;> simp [liftSign] <;> rfl

open private Projective.normalized_relation ProjectiveNormalForm.operatorFrame_iff
  ProjectiveCertificate.frame_iff
  from D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits

private theorem projectiveKey (full : Bool) (p : Fin 48) :
    Projective.orbitEquiv full (Quot.mk (Projective.Rel full) (Projective.embed p)) =
      (Klein64ProjectiveMarkedOrbits.ProjectiveCertificate.certificate full).key p := by
  let c := Klein64ProjectiveMarkedOrbits.ProjectiveCertificate.certificate full
  apply (Projective.orbitEquiv full).symm.injective
  rw [Equiv.symm_apply_apply]
  change Quot.mk (Projective.Rel full) (Projective.embed p) =
    Quot.mk (Projective.Rel full) (Projective.embed (c.representative (c.key p)))
  apply Quot.sound
  apply (Projective.normalized_relation full ..).mpr
  apply (ProjectiveNormalForm.operatorFrame_iff full ..).mpr
  apply (ProjectiveCertificate.frame_iff full ..).mpr
  exact ⟨(c.witness p).1, (c.witness p).2, c.reaches p⟩

private theorem forget_agrees_with_labels (full : Bool)
    (i : Fin (SignedCertificate.classCount full) × Bool) :
    Projective.orbitEquiv full (forgetSigns full ((Signed.orbitEquiv full).symm i)) =
      projectLabel full i := by
  let p := (Klein64MarkedOrbits.SignedCertificate.certificate full).representative i
  have related := Quot.sound (onNormalPairs full p)
  change Projective.orbitEquiv full (Quot.mk _ (asProjective (Signed.embed p))) = projectLabel full i
  rw [related]
  exact projectiveKey full (projectPoint p.1)

/-- The number of signed simultaneous-conjugacy classes over a projective class. -/
noncomputable def fiberSize (full : Bool) (p : ProjectiveOrbits full) : Nat :=
  Nat.card { s : SignedOrbits full // forgetSigns full s = p }

/-- The number of projective simultaneous-conjugacy classes with the given lift multiplicity. -/
noncomputable def countClassesWith (full : Bool) (n : Nat) : Nat :=
  Nat.card { p : ProjectiveOrbits full // fiberSize full p = n }

private theorem card_count_filter {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    Nat.card { a : A // p a } = (Finset.univ.filter p).card := by
  let e : {a : A // p a} ≃ ↥(Finset.univ.filter p) :=
    Equiv.subtypeEquivRight (fun a => by simp)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem fiberSize_key (full : Bool) (p : ProjectiveOrbits full) :
    fiberSize full p = preimageCount full (Projective.orbitEquiv full p) := by
  unfold fiberSize preimageCount
  rw [← card_count_filter]
  apply Nat.card_congr
  let sKey : SignedOrbits full ≃ (Fin (SignedCertificate.classCount full) × Bool) := Signed.orbitEquiv full
  apply sKey.subtypeEquiv
  intro s
  have formula := forget_agrees_with_labels full (sKey s)
  change Projective.orbitEquiv full (forgetSigns full (sKey.symm (sKey s))) =
    projectLabel full (sKey s) at formula
  rw [sKey.symm_apply_apply s] at formula
  exact ⟨fun h => formula.symm.trans (congrArg (Projective.orbitEquiv full) h),
    fun h => (Projective.orbitEquiv full).injective (formula.trans h)⟩

private theorem countClassesWith_key (full : Bool) (n : Nat) :
    countClassesWith full n = classesWith full n := by
  unfold countClassesWith classesWith
  rw [← card_count_filter]
  let pKey : ProjectiveOrbits full ≃ Fin (ProjectiveCertificate.classCount full) := Projective.orbitEquiv full
  exact Nat.card_congr (pKey.subtypeEquiv
    (fun p => (fiberSize_key full p) ▸ Iff.rfl))

private theorem onlyFiberSizes (full : Bool) :
    ∀ k : Fin (ProjectiveCertificate.classCount full),
      preimageCount full k = 0 ∨ preimageCount full k = 2 ∨ preimageCount full k = 4 := by
  cases full <;> decide +kernel

/-- The projective classes whose ordered generators admit a signed solution. -/
noncomputable def liftableCount (full : Bool) : Nat :=
  Nat.card { p : ProjectiveOrbits full // ∃ s, forgetSigns full s = p }

private theorem liftable_iff (full : Bool) (p : ProjectiveOrbits full) :
    (∃ s, forgetSigns full s = p) ↔ 0 < preimageCount full (Projective.orbitEquiv full p) := by
  let sKey : SignedOrbits full ≃ (Fin (SignedCertificate.classCount full) × Bool) := Signed.orbitEquiv full
  unfold preimageCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨sKey s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h := forget_agrees_with_labels full (sKey s)
    change Projective.orbitEquiv full (forgetSigns full (sKey.symm (sKey s))) = _ at h
    rw [sKey.symm_apply_apply s, hs] at h
    exact h.symm
  · rintro ⟨i,hi⟩
    exact ⟨sKey.symm i, (Projective.orbitEquiv full).injective
      ((forget_agrees_with_labels full i).trans (Finset.mem_filter.mp hi).2)⟩

private theorem computedLiftable (full : Bool) : liftableCount full = if full then 9 else 12 := by
  let pKey : ProjectiveOrbits full ≃ Fin (ProjectiveCertificate.classCount full) := Projective.orbitEquiv full
  unfold liftableCount
  rw [Nat.card_congr (pKey.subtypeEquiv (q := fun k => 0 < preimageCount full k) (liftable_iff full)), card_count_filter]
  cases full <;> decide +kernel

/-- The signed-to-projective map has only zero-, two-, and four-element fibers.
Their multiplicities are (2,2,10) under even frame changes and (2,2,7) under all
frame changes. Thus two projective classes are obstructed for either frame group. -/
theorem marked_lift_fibers (full : Bool) :
    (∀ p : ProjectiveOrbits full, fiberSize full p = 0 ∨ fiberSize full p = 2 ∨ fiberSize full p = 4) ∧
    (countClassesWith full 0, countClassesWith full 2, countClassesWith full 4) =
      (if full then (2,2,7) else (2,2,10)) ∧
    liftableCount full = (if full then 9 else 12) := by
  refine ⟨fun p => ?_, ?_, computedLiftable full⟩
  · rw [fiberSize_key]
    exact onlyFiberSizes full _
  · simp only [countClassesWith_key, computedFibers]

end D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers
