import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat

/-! Source-bound equality observation of exact cancellation. The residual law
retains the complete infinite-tail, Loewner and complex-disk conclusions. -/

set_option autoImplicit false
noncomputable section
universe u

open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat

abbrev signature : Signature where
  Params := Type u
  State ι := Matrix ι ι ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ ι := Matrix ι ι ℂ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} := realize _ (fun _ _ x y => x = y) (fun e => nomatch e)
def rejected : Realization signature.{u} := realize _ (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [Fintype ι] (A B : Matrix ι ι ℂ) (T : ℕ → Matrix ι ι ℂ)
    (hT : ∀ k, (T k).PosSemidef) (hs : Summable (fun k => ‖T k‖)),
      (∀ n, R.readout () ι (filtered A B T n) (A - residual T n)) ∧
      (type_of% ((three_radius_certificate A B T hT hs).2))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  exact (@h (ULift.{u} Unit) inferInstance 0 0 (fun _ => 0)
    (fun _ => Matrix.PosSemidef.zero) (by simp)).1 0

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨ULift.{u} Unit, 0, (fun _ _ => 1), ?_⟩
  intro h
  have he : (fun _ _ : ULift.{u} Unit => (1 : ℂ)) = 0 := Eq.mp (congrFun h 0) rfl
  have hz := congrFun (congrFun he (ULift.up ())) (ULift.up ())
  exact one_ne_zero hz

def family : Registration arena.{u} (type_of% (@three_radius_certificate.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_radius_certificate.{u}, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@three_radius_certificate.{u}) (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.OppositeTurnHeat
