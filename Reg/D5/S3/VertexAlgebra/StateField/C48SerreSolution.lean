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

private abbrev arena (k : ℂ) (F : ℍ → ℂ) : Arena where
  signature := signature
  Law R := R.readout () () (mlde k F) 0

private def solutionFamily (k : ℂ) (F : ℍ → ℂ) (h : mlde k F = 0) :
    Registration (arena k F) (mlde k F = 0) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨h, rejected, id⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ actual rejected id
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    intro hEq
    exact (one_ne_zero : (1 : ℍ → ℂ) ≠ 0) (Eq.mp (congrFun hEq 0) rfl)

def numeratorFamily : Registration (arena 24 (numerator : ℍ → ℂ)) (type_of% numerator_solves_mlde) :=
  solutionFamily 24 (numerator : ℍ → ℂ) numerator_solves_mlde

def numeratorAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    numerator_solves_mlde (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48SerreSolution.numerator_solves_mlde.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48SerreSolution.numeratorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena 24 (numerator : ℍ → ℂ)⟩
  objectArena := .source ⟨arena 24 (numerator : ℍ → ℂ)⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena 24 (numerator : ℍ → ℂ)) ⟨numeratorFamily⟩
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

def characterFamily : Registration (arena 0 character) (type_of% character_solves_mlde) :=
  solutionFamily 0 character character_solves_mlde

def characterAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    character_solves_mlde (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.StateField.C48SerreSolution.character_solves_mlde.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48SerreSolution.characterFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena 0 character⟩
  objectArena := .source ⟨arena 0 character⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena 0 character) ⟨characterFamily⟩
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
