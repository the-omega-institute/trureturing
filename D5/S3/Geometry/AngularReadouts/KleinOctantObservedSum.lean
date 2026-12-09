/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantObservedSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantObservedSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weighted sum over geometric configurations compatible with a sparse noisy trace equals a sum of component products over the unresolved clause winners. An inconsistent source or a graph with no coloring contributes zero. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantParityFactors

namespace D5.S3.Geometry.AngularReadouts.KleinOctantObservedSum
open KleinOctantMaskedAssignments KleinOctantPartialReadings KleinOctantParityBranches
open KleinOctantParityFactors KleinOctantUniformFormula ExactOneRookBlocks
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (T : Trace F) (p : Plan m)
variable {R : Type*} [CommSemiring R] (W : Fin v → Bool → R)

private theorem subtype_sum {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P]
    [Fintype {a // P a}] (f : A → R) : (∑ a : {a // P a}, f a.val)=∑ a, if P a then f a else 0 := by
  classical
  rw [←Finset.sum_subtype (Finset.univ.filter P) (by simp) f,Finset.sum_filter]

noncomputable local instance branches : Fintype (Branch p) := Fintype.ofFinite _

noncomputable def term (b : Branch p) : R := open scoped Classical in
  ∑ a : Fin v → Bool, if residual F T p b a then ∏ x, W x (a x) else 0

theorem partition_of_excluded (sound : Excluded F T p) : traceValue F T W = ∑ b, term F T p W b := by
  classical
  let _ := KleinOctantUniformFormula.assnType F
  let _ := KleinOctantUniformFormula.chartType F
  unfold traceValue term
  rw [←(assignments F).sum_comp,Finset.sum_comm]
  simp_rw [KleinOctantPartialReadings.normalize]
  change (∑ a : {a // Satisfies F a}, if sources F T ∧ ∀ x, unary F T x (a.val x)
    then ∏ x, W x (a.val x) else 0)=_
  rw [subtype_sum (Satisfies F) (fun a => if sources F T ∧ ∀ x, unary F T x (a x)
    then ∏ x, W x (a x) else 0)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [residual_of_excluded F T p sound]
  by_cases h : Satisfies F a ∧ sources F T ∧ ∀ x, unary F T x (a x)
  · simp [h]
  · simp only [h,false_and,ite_false,Finset.sum_const_zero]
    by_cases ok : Satisfies F a
    · simp [ok,show ¬(sources F T ∧ ∀ x, unary F T x (a x)) from fun v => h ⟨ok,v⟩]
    · simp [ok]

theorem partition (sound : Sound F T p) : traceValue F T W = ∑ b, term F T p W b :=
  partition_of_excluded F T p W (Sound.excluded F T sound)

noncomputable def literal (b : Branch p) (x : Fin v) (d : Bool) : R :=
  open scoped Classical in if pins F p T b x d then W x d else 0

attribute [local instance] KleinOctantParityFactors.componentType

theorem branch_product (b : Branch p) (src : sources F T) (base : Colors F p) :
    term F T p W b=∏ c, (side F p (literal F T p W b) base c true+
      side F p (literal F T p W b) base c false) := by
  classical
  let _ := KleinOctantParityFactors.colorType F p
  rw [←factor F p,subtype_sum (Coloring F p) (fun a => ∏ x, literal F T p W b x (a x))]
  unfold term
  apply Finset.sum_congr rfl
  intro a _
  rw [graph_iff]
  by_cases ok : Coloring F p a
  · by_cases masks : ∀ x, pins F p T b x (a x)
    · simp [src,ok,masks,literal]
    · simp only [src,ok,masks,and_false,ite_false,ite_true]
      obtain ⟨x,hx⟩ := not_forall.mp masks
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [literal,hx])).symm
  · simp [src,ok]

theorem impossible (b : Branch p) (h : ¬sources F T ∨ IsEmpty (Colors F p)) :
    term F T p W b=0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  have no : ¬ residual F T p b a := by
    intro hr
    obtain ⟨src,col,_⟩ := (graph_iff ..).mp hr
    rcases h with ns|empty
    · exact ns src
    · exact empty.false ⟨a,col⟩
  simp [no]

end D5.S3.Geometry.AngularReadouts.KleinOctantObservedSum
