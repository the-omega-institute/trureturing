import D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference
noncomputable section
open _root_.D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature ℂˣ
  (fun _ => Bool) (fun _ => ℝ × ℝ)

def actual : Realization signature :=
  realize signature (fun _ gain interior => readings gain interior) (fun e => nomatch e)

/-- A clock-only comparator always returns the boundary route reading. -/
def blind : Realization signature :=
  realize signature (fun _ gain _ => readings gain false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (gain : ℂˣ) (interior : Bool),
    R.readout () gain interior = (16/25, if interior then 225/3034 else 1/10)

private theorem port_changes : readings 1 false ≠ readings 1 true := by
  rw [equal_clock_distinct_ports, equal_clock_distinct_ports]
  norm_num

private theorem blind_fails : ¬ arena.Law blind := by
  intro law
  apply port_changes
  exact (law 1 true).trans (equal_clock_distinct_ports 1 true).symm

private theorem varies : ObservationalDependence signature actual := by
  intro _
  exact ⟨1, false, true, port_changes⟩

def evidence : Registration arena (type_of% @equal_clock_distinct_ports) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨equal_clock_distinct_ports,blind,blind_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blind blind_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@equal_clock_distinct_ports) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference.unit
  realizationName := `Reg.D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ gain interior => readings gain interior) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference
