/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Variable vertices carry the two assignment weights and literal occurrences have weight one. The sum of products over quota independent sets of the numbered graph equals the weighted model count over any commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTable

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueWeights
open Complexity.SAT KleinOctantSATClauseFreeVariables KleinOctantSATFirstTrueGraph
open KleinOctantSATFirstTrueBijection KleinOctantSATFirstTrueTable
set_option autoImplicit false
variable (f : CNF) {R : Type} [CommSemiring R] (w : Var f → Bool → R)

def weight : Vertex f → R
  | .inl (v,b) => w v b
  | .inr _ => 1

theorem marked_product (a : Var f → Bool) :
    (∏ x : Vertex f, if mark f a x then weight f w x else 1) = ∏ v, w v (a v) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  have per (v : Var f) :
      (∏ b : Bool, if mark f a (.inl (v,b)) then weight f w (.inl (v,b)) else 1) = w v (a v) := by
    cases h : a v <;> simp [mark,weight,h]
  simp only [weight,ite_self,Finset.prod_const_one,mul_one]
  exact Finset.prod_congr rfl (fun v _ => per v)

theorem file_product (a : Sat f) :
    (∏ i, if (fileEquiv f a).val i then weight f w ((number f).symm i) else 1) =
    ∏ v, w v (a.val v) := by
  rw [←(number f).prod_comp]
  simpa only [fileEquiv,renumber,equiv,KleinOctantSATFirstTrueBijection.encode,Equiv.trans_apply,
    Equiv.coe_fn_symm_mk,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_apply_apply] using marked_product f w a.val

open scoped Classical in
theorem weighted :
    (∑ s : FileSet f, ∏ i, if s.val i then weight f w ((number f).symm i) else 1) =
    ∑ a : Sat f, ∏ v, w v (a.val v) := by
  rw [←(fileEquiv f).sum_comp]
  exact Finset.sum_congr rfl (fun a _ => file_product f w a)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueWeights
