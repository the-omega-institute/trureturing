import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.ProjectionRange.TwoVectorWidth
import Reg.Support.SingleDependentReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
universe u
namespace Reg.D5.S3.Geometry.ProjectionRange.TwoVectorWidth

open _root_.D5.S3.Geometry.ProjectionRange.TwoVectorWidth
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open scoped InnerProductSpace RealInnerProductSpace

abbrev Params := Σ E : Type u, Σ _ : NormedAddCommGroup E, E

def candidate (p : Params.{u}) (v : p.1) : p.1 :=
  letI := p.2.1
  longestDiagonal p.2.2 v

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
  realize sig (fun _ p v => candidate p v) (fun e => nomatch e)

def erased : Realization sig.{u} :=
  realize sig (fun _ p _ => letI := p.2.1; 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
    let width := Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫_ℝ^2) / max ‖u+v‖ ‖u-v‖
    visibleError u v (R.readout () ⟨E,inferInstance,u⟩ v) = width ∧
      IsLeast (Set.range (visibleError u v)) width

private abbrev W := EuclideanSpace ℝ (ULift.{u} Unit)

private def one : W.{u} := EuclideanSpace.single ⟨()⟩ 1

private theorem norm_one : ‖one.{u}‖=1 := by simp [one]

private theorem erased_fails : ¬arena.{u}.Law erased := by
  intro law
  have bad := (law (0:W.{u}) one).1
  have keep (z : W.{u}) : (ℝ ∙ (0:W.{u}))ᗮ.starProjection z=z := by
    simp only [Submodule.span_zero_singleton,Submodule.bot_orthogonal_eq_top]
    exact Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  change visibleError 0 one (0:W.{u}) = _ at bad
  simp [visibleError,keep,norm_one] at bad

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨W.{u},inferInstance,0⟩,0,one,?_⟩
  change longestDiagonal (0:W.{u}) 0 ≠ longestDiagonal (0:W.{u}) one
  intro eq
  have h := congrArg norm eq
  simp [longestDiagonal,norm_one] at h

def evidence : Registration arena.{u} (type_of% (@two_vector_width.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_vector_width.{u},erased,erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased,?_,rfl,erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def widthRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_vector_width.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.ProjectionRange.TwoVectorWidth.two_vector_width.audit
  realizationName := `Reg.D5.S3.Geometry.ProjectionRange.TwoVectorWidth.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p v => candidate p v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProjectionRange.TwoVectorWidth
    definition := none
    coordinates := #[0,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","fn","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms widthRegistration

end Reg.D5.S3.Geometry.ProjectionRange.TwoVectorWidth
