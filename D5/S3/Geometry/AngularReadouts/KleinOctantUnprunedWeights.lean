/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantUnprunedWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantUnprunedWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Giving unit weight to private variables preserves the entire original witness polynomial on geometric instances where parity propagation cannot eliminate a single winner. This subclass still projects to the generic permanent. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantUnprunedFormula
import D5.S3.Geometry.AngularReadouts.KleinOctantPropagatedProjection
import D5.S3.Geometry.AngularReadouts.KleinOctantPrefixPermanent
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantUnprunedWeights
open ExactOneRookBlocks KleinOctantUnprunedFormula KleinOctantParityClosure KleinOctantPartialReadings
open KleinOctantUniformFormula KleinOctantMaskedAssignments KleinOctantPropagatedProjection
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)

abbrev emptyTrace := KleinOctantOccurrenceWeights.emptyTrace F
theorem domains (x : Fin v) (b : Bool) : unary F (emptyTrace F) x b := KleinOctantOccurrenceWeights.domains F x b

theorem fixed_point (c : Fin (m+(m*3)*5)) :
    reduced (formula F) (emptyTrace (formula F)) c=none := by
  apply (remaining ..).mpr
  have eq : unary (formula F) (emptyTrace (formula F)) = fun _ _ => True := by
    funext x b; exact propext ⟨fun _ => trivial,fun _ => domains _ x b⟩
  rw [eq,unpruned]
  simp

abbrev liftWeight {R : Type*} [One R] (W : Fin v → Bool → R) :=
  KleinOctantOccurrenceWeights.liftWeight (k:=6) (m:=m) W

theorem preserved {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    value (formula F) (liftWeight W)=value F W :=
  KleinOctantOccurrenceWeights.preserved F copyLink W

theorem trace_preserved {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    traceValue (formula F) (emptyTrace (formula F)) (liftWeight W)=value F W :=
  KleinOctantOccurrenceWeights.trace_preserved F copyLink W

theorem permanent {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    let F := ExactOnePermutationFormula.formula n
    traceValue (formula F) (emptyTrace (formula F)) (liftWeight (KleinOctantPrefixPermanent.weight A))=A.permanent := by
  dsimp only
  rw [trace_preserved,KleinOctantPrefixPermanent.projection]

end D5.S3.Geometry.AngularReadouts.KleinOctantUnprunedWeights
