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

namespace D5.S3.Geometry.AngularReadouts.KleinOctantUnprunedWeights
open ExactOneRookBlocks KleinOctantUnprunedFormula KleinOctantParityClosure KleinOctantPartialReadings
open KleinOctantUniformFormula KleinOctantMaskedAssignments KleinOctantPropagatedProjection
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)

def emptyTrace : Trace F := fun _ _ => []
theorem domains (x : Fin v) (b : Bool) : unary F (emptyTrace F) x b := by
  simp [unary,copyMask,winnerMask,localOK,emptyTrace]

theorem fixed_point (c : Fin (m+(m*3)*5)) :
    reduced (formula F) (emptyTrace (formula F)) c=none := by
  apply (remaining ..).mpr
  have eq : unary (formula F) (emptyTrace (formula F)) = fun _ _ => True := by
    funext x b; exact propext ⟨fun _ => trivial,fun _ => domains _ x b⟩
  rw [eq,unpruned]
  simp

def liftWeight {R : Type*} [One R] (W : Fin v → Bool → R) (i : Fin (v+(m*3)*6)) (b : Bool) :=
  Sum.elim (fun x => W x b) (fun _ => 1) (index.symm i)

private theorem product_weight {R : Type*} [CommMonoid R] (W : Fin v → Bool → R)
    (a : Fin v → Bool) : (∏ i, liftWeight (m:=m) W i (fill F a i))=∏ x, W x (a x) := by
  classical
  rw [← index.prod_comp (fun i => liftWeight (m:=m) W i (fill F a i)), Fintype.prod_sum_type]
  simp [liftWeight,fill,pack]

theorem preserved {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    value (formula F) (liftWeight W)=value F W := by
  classical
  rw [KleinOctantUniformFormula.weighted,KleinOctantUniformFormula.weighted]
  let _ := KleinOctantUniformFormula.assnType F
  let _ := KleinOctantUniformFormula.assnType (formula F)
  rw [← (solutions F).sum_comp (fun a => ∏ i, liftWeight W i (a.val i))]
  exact Finset.sum_congr rfl (fun a _ => product_weight F W a.val)

theorem trace_preserved {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    traceValue (formula F) (emptyTrace (formula F)) (liftWeight W)=value F W := by
  classical
  rw [specialize]
  have src : sources (formula F) (emptyTrace (formula F)) := by simp [sources,localOK,emptyTrace]
  simp only [ite_eq_left src]
  have eq : masked (formula F) (emptyTrace (formula F)) (liftWeight W)=liftWeight (m:=m) W := by
    funext i b; simp [masked,domains]
  rw [eq,preserved]

theorem permanent {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    let F := ExactOnePermutationFormula.formula n
    traceValue (formula F) (emptyTrace (formula F)) (liftWeight (KleinOctantPrefixPermanent.weight A))=A.permanent := by
  dsimp only
  rw [trace_preserved,KleinOctantPrefixPermanent.projection]

end D5.S3.Geometry.AngularReadouts.KleinOctantUnprunedWeights
