/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantMaskedAssignments
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantMaskedAssignments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The masked trace sum is a zero specialization of the original witness polynomial. Assignments satisfying the unary masks have exactly one free bit per two-valued variable when no domain is empty. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPartialReadings

namespace D5.S3.Geometry.AngularReadouts.KleinOctantMaskedAssignments
open KleinOctantPartialReadings KleinOctantUniformFormula KleinOctantFormulaSignals ExactOneRookBlocks
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (T : Trace F)

noncomputable def masked {R : Type*} [Zero R] (W : Fin v → Bool → R) (x : Fin v) (b : Bool) : R :=
  open scoped Classical in if unary F T x b then W x b else 0

noncomputable def traceValue {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) : R :=
  open scoped Classical in
  let _ := KleinOctantUniformFormula.chartType F
  ∑ z : Config F, if Compatible F T z then ∏ x, W x (read F (data F z.val) x) else 0

theorem specialize {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    traceValue F T W = (open scoped Classical in if sources F T then value F (masked F T W) else 0) := by
  classical
  let _ := KleinOctantUniformFormula.assnType F
  let _ := KleinOctantUniformFormula.chartType F
  unfold traceValue
  rw [← (assignments F).sum_comp]
  by_cases src : sources F T
  · simp only [ite_eq_left src,KleinOctantUniformFormula.weighted]
    apply Finset.sum_congr rfl
    intro a _
    rw [show (Compatible F T (assignments F a)) ↔ _ from normalize F T a]
    by_cases ok : ∀ x, unary F T x (a.val x)
    · simp [src,ok,masked]
      rfl
    · simp only [and_iff_right src,ite_eq_right ok]
      obtain ⟨x,hx⟩ := not_forall.mp ok
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [masked,hx])).symm
  · simp [KleinOctantPartialReadings.normalize,src]

abbrev Free := {x : Fin v // unary F T x false ∧ unary F T x true}
abbrev Candidates := {a : Fin v → Bool // ∀ x, unary F T x (a x)}

noncomputable def freeBits (consistent : ∀ x, ∃ b, unary F T x b) :
    Candidates F T ≃ (Free F T → Bool) := by
  classical
  let restore (b : Free F T → Bool) (x : Fin v) :=
    if h : unary F T x false ∧ unary F T x true then b ⟨x,h⟩ else decide (unary F T x true)
  have ok (b x) : unary F T x (restore b x) := by
    unfold restore
    split
    next h => cases b ⟨x,h⟩ <;> simp_all
    next _ =>
      by_cases yes : unary F T x true
      · simp [yes]
      · obtain ⟨t,ht⟩ := consistent x
        cases t <;> simp_all
  refine ⟨fun a x => a.val x,fun b => ⟨restore b,ok b⟩,?_,?_⟩
  · intro a
    apply Subtype.ext
    funext x
    change restore (fun y => a.val y) x = a.val x
    unfold restore
    split
    · rfl
    · have ha := a.property x
      cases h : a.val x <;> simp_all
  · intro b
    funext x
    simp [restore,x.property]

theorem candidate_count (consistent : ∀ x, ∃ b, unary F T x b) :
    Nat.card (Candidates F T) = 2 ^ Nat.card (Free F T) := by
  rw [Nat.card_congr (freeBits F T consistent),Nat.card_fun,Nat.card_eq_fintype_card (α := Bool)]
  rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantMaskedAssignments
