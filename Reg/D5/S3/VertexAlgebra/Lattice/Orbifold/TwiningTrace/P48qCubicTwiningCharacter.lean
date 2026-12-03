import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.VertexAlgebra.Lattice.Orbifold.TwiningTrace.P48qCubicTwiningCharacter

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.Lattice.Orbifold.P48qCubicTwiningCharacter

namespace Reg.D5.S3.VertexAlgebra.Lattice.Orbifold.TwiningTrace.P48qCubicTwiningCharacter

abbrev signature : Signature where
  Params := Unit
  State _ := ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℂ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (τ : ℂ) (_ : 0 < τ.im),
    r.readout () () (actualCubicTwiningCharacter (-1 / τ)) (nativeTwistedCharacter τ) ∧
      nativeTwistedCharacter (-1 / τ) = actualCubicTwiningCharacter τ

private theorem bridge :
    (type_of% (@actual_cubic_trace_S_interchange)) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected :=
  fun h => (h Complex.I (by simp)).1

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have h : (1 : ℂ) = 0 := Eq.mp (congrFun he 0) rfl
  exact one_ne_zero h

def family : Registration arena (type_of% (@actual_cubic_trace_S_interchange)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp actual_cubic_trace_S_interchange, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      cases e
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@actual_cubic_trace_S_interchange) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.Lattice.Orbifold.TwiningTrace.P48qCubicTwiningCharacter.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.Lattice.Orbifold.TwiningTrace.P48qCubicTwiningCharacter.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.Lattice.Orbifold.TwiningTrace.P48qCubicTwiningCharacter
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.VertexAlgebra.Lattice.Orbifold.TwiningTrace.P48qCubicTwiningCharacter
