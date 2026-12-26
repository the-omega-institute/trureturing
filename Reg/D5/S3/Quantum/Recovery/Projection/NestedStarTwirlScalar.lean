import D5.S3.Quantum.Recovery.Projection.NestedStarTwirlScalar
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.Projection.NestedStarTwirlScalar.HighFactor
open _root_.NestedStarTwirlScalar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℝ × ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ z p => (z.2*(2-(z.1+1)*(1-z.2))-1)*p*(1-p)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ l e p : ℝ, l≠0 →
    Q l e (1-e) (1-l*(1-e)) p=V.readout () (l,e) p
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 (3/4) 0 (by norm_num)
  change Q 1 (3/4) (1-3/4) (1-1*(1-3/4)) 0=1 at hc
  rw [high_factor 1 (3/4) 0 (by norm_num)] at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(1,3/4),0,1/2,?_⟩
  change ((3/4:ℝ)*(2-(1+1)*(1-3/4))-1)*0*(1-0) ≠
    ((3/4:ℝ)*(2-(1+1)*(1-3/4))-1)*(1/2)*(1-1/2)
  norm_num
def family : Registration arena (type_of% @_root_.NestedStarTwirlScalar.high_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.NestedStarTwirlScalar.high_factor,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.NestedStarTwirlScalar.high_factor) (Realization sig) Unit Unit where
  unitName := `NestedStarTwirlScalar.high_factor.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.NestedStarTwirlScalar.HighFactor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ z p => (z.2*(2-(z.1+1)*(1-z.2))-1)*p*(1-p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.NestedStarTwirlScalar
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.NestedStarTwirlScalar.HighFactor
