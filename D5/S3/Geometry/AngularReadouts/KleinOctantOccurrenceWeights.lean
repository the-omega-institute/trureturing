/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantOccurrenceWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantOccurrenceWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unit weights on private occurrence variables preserve every original weight product and the full five-port witness sum for any uniquely extending Boolean copy link. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceCopy
import D5.S3.Geometry.AngularReadouts.KleinOctantMaskedAssignments

namespace D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceWeights
open ExactOneRookBlocks KleinOctantOccurrenceCopy KleinOctantPartialReadings
open KleinOctantUniformFormula KleinOctantMaskedAssignments
set_option autoImplicit false
variable {v m k h : ℕ} (F : Formula v m) (L : Link k h)

def emptyTrace : Trace F := fun _ _ => []
theorem domains (x : Fin v) (b : Bool) : unary F (emptyTrace F) x b := by
  simp [unary,copyMask,winnerMask,localOK,emptyTrace]

def liftWeight {R : Type*} [One R] (W : Fin v → Bool → R) (i : Fin (v+(m*3)*k)) (b : Bool) :=
  Sum.elim (fun x => W x b) (fun _ => 1) (index.symm i)

private theorem product_weight {R : Type*} [CommMonoid R] (W : Fin v → Bool → R)
    (a : Fin v → Bool) : (∏ i, liftWeight (k:=k) (m:=m) W i (fill F L a i))=∏ x, W x (a x) := by
  classical
  rw [← index.prod_comp (fun i => liftWeight (k:=k) (m:=m) W i (fill F L a i)), Fintype.prod_sum_type]
  simp [liftWeight,fill,pack]

theorem preserved {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    value (formula F L) (liftWeight (k:=k) W)=value F W := by
  classical
  rw [KleinOctantUniformFormula.weighted,KleinOctantUniformFormula.weighted]
  let _ := KleinOctantUniformFormula.assnType F
  let _ := KleinOctantUniformFormula.assnType (formula F L)
  rw [← (solutions F L).sum_comp (fun a => ∏ i, liftWeight (k:=k) W i (a.val i))]
  exact Finset.sum_congr rfl (fun a _ => product_weight F L W a.val)

theorem trace_preserved {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    traceValue (formula F L) (emptyTrace (formula F L)) (liftWeight (k:=k) W)=value F W := by
  classical
  rw [specialize]
  have src : sources (formula F L) (emptyTrace (formula F L)) := by simp [sources,localOK,emptyTrace]
  simp only [ite_eq_left src]
  have eq : masked (formula F L) (emptyTrace (formula F L)) (liftWeight (k:=k) W)=liftWeight (k:=k) (m:=m) W := by
    funext i b; simp [masked,domains]
  rw [eq,preserved]

end D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceWeights
