import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion
import Reg.Support.SingleDependentReadout

/-! Edge-identifier observation for the expanded Petersen base. -/

namespace Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion

open _root_.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion.Base
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => EdgeId)
    (fun _ => Vertex × Vertex)

def actual : Realization signature :=
  realize signature (fun _ _ edge => baseEdge edge) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Function.Injective (R.readout () ())

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h01 : (0 : EdgeId) ≠ 1 := by decide
  exact h01 (@h 0 1 rfl)

def family : Registration arena (type_of% (@baseEdge_injective)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨baseEdge_injective, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    change baseEdge 0 ≠ baseEdge 1
    intro h
    have h01 : (0 : EdgeId) ≠ 1 := by decide
    exact h01 (baseEdge_injective h)

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@baseEdge_injective) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion.Base.baseEdge_injective.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ edge => baseEdge edge) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion
