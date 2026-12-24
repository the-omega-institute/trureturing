import D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality.DefectComposition
open _root_.ProjectionIndex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ R S => (1-1/R)+(1/R)*(1-1/S)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (R S : ℝ), R ≠ 0 → S ≠ 0 →
    1-1/(R*S) = V.readout () R S
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 2 2 (by norm_num) (by norm_num)
  change (1:ℝ)-1/(2*2)=0 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨1,1,2,?_⟩
  change (1-1/(1:ℝ))+(1/1)*(1-1/1) ≠ (1-1/1)+(1/1)*(1-1/2)
  norm_num
def family : Registration arena (type_of% @_root_.ProjectionIndex.defect_compose) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ProjectionIndex.defect_compose,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.ProjectionIndex.defect_compose) (Realization sig) Unit Unit where
  unitName := `ProjectionIndex.defect_compose.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality.DefectComposition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ R S => (1-1/R)+(1/R)*(1-1/S)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality.DefectComposition

namespace Reg.D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality.BinomialTurn
open _root_.ProjectionIndex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization sig :=
  realize sig (fun _ _ b => 30*b+13) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 100) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (N b : ℕ), b ≤ N →
    ((b+18)*(N-b) ≥ (b+1)*(N-b+13) ↔ V.readout () () b ≤ 17*N)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 0 (by norm_num)
  change ((0+18)*(1-0) ≥ (0+1)*(1-0+13) ↔ 100 ≤ 17*1) at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(),0,1,?_⟩
  change 30*0+13 ≠ 30*1+13
  decide
def family : Registration arena (type_of% @_root_.ProjectionIndex.binomial_ratio_turn) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ProjectionIndex.binomial_ratio_turn,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.ProjectionIndex.binomial_ratio_turn) (Realization sig) Unit Unit where
  unitName := `ProjectionIndex.binomial_ratio_turn.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality.BinomialTurn.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ b => 30*b+13) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.ProjectionIndexDuality.BinomialTurn

end
