import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.ProjectionRange.ReflectedChordGram
import Reg.Support.SingleDependentReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
universe u
namespace Reg.D5.S3.Geometry.ProjectionRange.ReflectedChordGram

open _root_.D5.S3.Geometry.ProjectionRange.ReflectedChordGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open scoped InnerProductSpace RealInnerProductSpace

abbrev Params := Σ E : Type u, Σ _ : NormedAddCommGroup E, Σ _ : InnerProductSpace ℝ E, E

def observed (p : Params.{u}) (v : p.1) : p.1 :=
  letI := p.2.1
  letI := p.2.2.1
  reflect p.2.2.2 v

abbrev sig : Signature where
  Params := Params.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig.{u} :=
  realize sig (fun _ p v => observed p v) (fun e => nomatch e)

def erased : Realization sig.{u} :=
  realize sig (fun _ p _ => letI := p.2.1; 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n u v : E),
    ‖u-v‖^2 * ‖u-R.readout () ⟨E,inferInstance,inferInstance,n⟩ v‖^2 = (‖u‖^2-‖v‖^2)^2 +
      4*(‖v‖^2*‖observe n u‖^2 + ‖u‖^2*‖observe n v‖^2 -
        (‖u‖^2+‖v‖^2)*⟪observe n u,observe n v⟫_ℝ - gram (observe n u) (observe n v)) ∧
    ‖u-v‖^2 + ‖u-reflect n v‖^2 =
      2*(‖u‖^2+‖v‖^2-2*⟪observe n u,observe n v⟫_ℝ) ∧
    (∀ a b : ℝ,
      (a+b=2*(‖u‖^2+‖v‖^2-2*⟪observe n u,observe n v⟫_ℝ) ∧
       a*b=(‖u‖^2-‖v‖^2)^2 + 4*(‖v‖^2*‖observe n u‖^2 + ‖u‖^2*‖observe n v‖^2 -
        (‖u‖^2+‖v‖^2)*⟪observe n u,observe n v⟫_ℝ - gram (observe n u) (observe n v))) ↔
      (a=‖u-v‖^2 ∧ b=‖u-reflect n v‖^2) ∨ (a=‖u-reflect n v‖^2 ∧ b=‖u-v‖^2)) ∧
    (‖u‖=‖v‖ →
      ‖u-v‖^2*‖u-reflect n v‖^2 =
        4*(‖u‖^2*‖observe n u-observe n v‖^2 - gram (observe n u) (observe n v)) ∧
      ‖u-v‖*‖u-reflect n v‖ ≤ 2*‖u‖*‖observe n u-observe n v‖ ∧
      (‖u-v‖*‖u-reflect n v‖ = 2*‖u‖*‖observe n u-observe n v‖ ↔
        gram (observe n u) (observe n v)=0) ∧
      (observe n u = observe n v ↔ u=v ∨ u=reflect n v) ∧
      ∀ N K : E, ⟪N,v⟫_ℝ=0 → ⟪K,reflect n v⟫_ℝ=0 →
        |⟪N,u⟫_ℝ| * |⟪K,u⟫_ℝ| ≤ ‖N‖*‖K‖*(2*‖u‖*‖observe n u-observe n v‖))

private abbrev W := EuclideanSpace ℝ (ULift.{u} Unit)

private def one : W.{u} := EuclideanSpace.single ⟨()⟩ 1

private theorem one_norm : ‖one.{u}‖=1 := by simp [one]

private theorem zero_reflect (x : W.{u}) : reflect (0:W.{u}) x=x := by
  have obs : observe (0:W.{u}) x=x := by
    simp only [observe,Submodule.span_zero_singleton,Submodule.bot_orthogonal_eq_top]
    exact Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  rw [reflect, Submodule.reflection_apply]
  change 2 • observe (0:W.{u}) x-x=x
  rw [obs,two_nsmul,add_sub_cancel_right]

private theorem erased_fails : ¬arena.{u}.Law erased := by
  intro h
  have bad := (h (0:W.{u}) 0 one).1
  have good := (reflected_chord_product (0:W.{u}) 0 one).1
  change ‖(0:W.{u})-one‖^2 * ‖(0:W.{u})-0‖^2 = _ at bad
  rw [←good,zero_reflect] at bad
  norm_num [one_norm] at bad

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨W.{u},inferInstance,inferInstance,(0:W.{u})⟩,0,one,?_⟩
  change reflect (0:W.{u}) 0 ≠ reflect (0:W.{u}) one
  rw [zero_reflect,zero_reflect]
  intro he
  have := congrArg norm he
  simp only [norm_zero,one_norm,zero_ne_one] at this

def evidence : Registration arena.{u} (type_of% (@reflected_chord_product.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflected_chord_product.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased,?_,rfl,erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def chordRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_chord_product.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.ProjectionRange.ReflectedChordGram.reflected_chord_product.audit
  realizationName := `Reg.D5.S3.Geometry.ProjectionRange.ReflectedChordGram.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p v => observed p v)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProjectionRange.ReflectedChordGram
    definition := none
    coordinates := #[0,3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms chordRegistration

end Reg.D5.S3.Geometry.ProjectionRange.ReflectedChordGram
