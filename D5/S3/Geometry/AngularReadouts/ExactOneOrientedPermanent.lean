/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Under the coordinate substitution, every full permutation has unit completion weight on the oriented-triple mask. The actual projected witness polynomial equals the permanent in all dimensions. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedGroupMinor

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedPermanent
open Finset Equiv ExactOneOrientedTripleCover ExactOneOrientedTripleProjection
open ExactOneOrientedCrossingSum ExactOneOrientedGroupProduct ExactOneOrientedSelectorBalance
open ExactOneOrientedSelectorWeights ExactOneOrientedFullSelectorSum ExactOneOrientedGroupMinor
set_option autoImplicit false
variable {q : ℕ} {R : Type*} [CommSemiring R]

private abbrev chosen (p : Perm (Fin q)) := encode (Function.Embedding.refl _) p
private abbrev fwd (p : Perm (Fin q)) (i : Fin q) := forward i (p i)

private theorem member (p : Perm (Fin q)) (s : Slot (q*q)) : s∈chosen p ↔
    (∃ i, s=fwd p i) ∨ ∃ i, s=backward i := by
  constructor
  · intro h
    rcases classify s (enabled_encode _ _ s h) with ⟨i,j,rfl⟩|⟨i,rfl⟩
    · obtain ⟨a,ha,hb⟩ := (forward_iff _ _ _ _).mp h
      exact Or.inl ⟨a,congrArg₂ forward ha.symm hb.symm⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (forward_iff _ _ _ _).mpr ⟨i,rfl,rfl⟩
    · exact (backward_iff _ _ _).mpr ⟨i,rfl⟩

private theorem x_cuts (p : Perm (Fin q)) (i : Fin q) :
    Sole (chosen p) parent (some (0,i)) (fwd p i) ∧ Sole (chosen p) target (some (0,i)) (backward i) := by
  constructor
  · refine ⟨(member ..).mpr (Or.inl ⟨i,rfl⟩),(group_forward ..).1,?_⟩
    intro t ht h
    rcases (member p t).mp ht with ⟨j,rfl⟩|⟨j,rfl⟩
    · have h := (group_forward j (p j)).1.symm.trans h
      exact congrArg (fwd p) (congrArg Prod.snd (Option.some.inj h))
    · have h := (group_backward j).1.symm.trans h
      simp at h
  · refine ⟨(member ..).mpr (Or.inr ⟨i,rfl⟩),(group_backward ..).2,?_⟩
    intro t ht h
    rcases (member p t).mp ht with ⟨j,rfl⟩|⟨j,rfl⟩
    · have h := (group_forward j (p j)).2.symm.trans h
      simp at h
    · have h := (group_backward j).2.symm.trans h
      exact congrArg backward (congrArg Prod.snd (Option.some.inj h))

private theorem y_cuts (p : Perm (Fin q)) (j : Fin q) :
    Sole (chosen p) parent (some (1,j)) (backward j) ∧ Sole (chosen p) target (some (1,j)) (fwd p (p.symm j)) := by
  constructor
  · refine ⟨(member ..).mpr (Or.inr ⟨j,rfl⟩),(group_backward ..).1,?_⟩
    intro t ht h
    rcases (member p t).mp ht with ⟨i,rfl⟩|⟨i,rfl⟩
    · have h := (group_forward i (p i)).1.symm.trans h
      simp at h
    · have h := (group_backward i).1.symm.trans h
      exact congrArg backward (congrArg Prod.snd (Option.some.inj h))
  · refine ⟨(member ..).mpr (Or.inl ⟨p.symm j,rfl⟩),((group_forward ..).2).trans (by rw [p.apply_symm_apply]),?_⟩
    intro t ht h
    rcases (member p t).mp ht with ⟨i,rfl⟩|⟨i,rfl⟩
    · have h := (group_forward i (p i)).2.symm.trans h
      exact congrArg (fwd p) (p.eq_symm_apply.mpr (congrArg Prod.snd (Option.some.inj h)))
    · have h := (group_backward i).2.symm.trans h
      simp at h

private theorem neutral_mass (X : Matrix (Fin q) (Fin q) R) (p : Perm (Fin q)) (g : Group q)
    (outside : ∀ i, some (0,i)≠g ∧ some (1,i)≠g) : groupMass X (chosen p) g=1 := by
  apply inactive_mass
  · intro t ht
    rcases (member p t).mp ht with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact fun h => (outside i).1 ((group_forward i (p i)).1.symm.trans h)
    · exact fun h => (outside i).2 ((group_backward i).1.symm.trans h)
  · intro t ht
    rcases (member p t).mp ht with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact fun h => (outside (p i)).2 ((group_forward i (p i)).2.symm.trans h)
    · exact fun h => (outside i).1 ((group_backward i).2.symm.trans h)
  · rintro ⟨⟨h,z⟩,b⟩ eq
    simp only [active,decide_eq_false_iff_not]
    rintro (rfl|rfl)
    · exact (outside _).1 eq
    · exact (outside _).2 eq

theorem group_unit (X : Matrix (Fin q) (Fin q) R) (p : Perm (Fin q)) (g : Group q) :
    groupMass X (encode (Function.Embedding.refl _) p) g=1 := by
  rcases g with _|⟨a,i⟩
  · exact neutral_mass X p none (by simp)
  · fin_cases a
    · have h := x_cuts p i
      have tag : group (triples q) (fwd p i)=some (0,i) := (group_forward ..).1
      change groupMass X (chosen p) (some (0,i))=1
      rw [← tag]
      exact sole_pair_mass X _ _ _ _ (Or.inl rfl) (tag ▸ h.1) (tag ▸ h.2) (by change (2 : Fin 4)≠1; decide)
    · have h := y_cuts p i
      have tag : group (triples q) (backward i)=some (1,i) := (group_backward ..).1
      change groupMass X (chosen p) (some (1,i))=1
      rw [← tag]
      exact sole_pair_mass X _ _ _ _ (Or.inr rfl) (tag ▸ h.1) (tag ▸ h.2) (by change (1 : Fin 4)≠2; decide)
    · exact neutral_mass X p _ (by simp)

theorem projection (X : Matrix (Fin q) (Fin q) R) :
    ExactOneMatchingWeights.total (mask (triples q)) (weights X)=X.permanent := by
  rw [full_sum,← Matrix.permanent_transpose X]
  simp [group_unit,Matrix.permanent,Matrix.transpose_apply]

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedPermanent
