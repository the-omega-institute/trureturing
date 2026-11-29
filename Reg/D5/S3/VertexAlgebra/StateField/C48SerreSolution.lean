import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.VertexAlgebra.StateField.C48SerreSolution

/-! Equality readouts for the analytic numerator and quotient equations. -/

set_option autoImplicit false

namespace Reg.D5.S3.VertexAlgebra.StateField.C48SerreSolution

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.StateField.C48SerreSolution
open UpperHalfPlane

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℍ → ℂ) (fun _ => (ℍ → ℂ) → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev numeratorArena : Arena where
  signature := signature
  Law R := R.readout () () (mlde 24 (numerator : ℍ → ℂ)) 0

private abbrev characterArena : Arena where
  signature := signature
  Law R := R.readout () () (mlde 0 character) 0

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro hEq
  exact (one_ne_zero : (1 : ℍ → ℂ) ≠ 0) (Eq.mp (congrFun hEq 0) rfl)

def numeratorFamily : Registration numeratorArena (type_of% numerator_solves_mlde) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨numerator_solves_mlde, rejected, id⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ actual rejected id
  dependence := dependence

def numeratorAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    numerator_solves_mlde (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48SerreSolution.numerator_solves_mlde.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48SerreSolution.numeratorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨numeratorArena⟩
  objectArena := .source ⟨numeratorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source numeratorArena ⟨numeratorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48SerreSolution
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def characterFamily : Registration characterArena (type_of% character_solves_mlde) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨character_solves_mlde, rejected, id⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ actual rejected id
  dependence := dependence

def characterAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    character_solves_mlde (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.StateField.C48SerreSolution.character_solves_mlde.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48SerreSolution.characterFamily
  realizationSource := none
  generated := false
  arena := .source ⟨characterArena⟩
  objectArena := .source ⟨characterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source characterArena ⟨characterFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48SerreSolution
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48SerreSolution
