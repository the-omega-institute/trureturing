import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar.HalfFactor
open _root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ s => (1-2*s^2)*(s^2+2*s-1)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (s : ℝ), s^2<1 → 4*(1-s^2)*(1/2-t02 s)=V.readout () () s
private theorem rejected_law : ¬arena.Law rejected := by
  intro h
  have hc := h 0 (by norm_num)
  change 4*(1-(0:ℝ)^2)*(1/2-t02 0)=0 at hc
  norm_num [t02,a,c] at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(),0,1/2,?_⟩
  change (1-2*(0:ℝ)^2)*(0^2+2*0-1) ≠ (1-2*((1/2:ℝ))^2)*((1/2)^2+2*(1/2)-1)
  norm_num
def family : Registration arena (type_of% @_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar.half_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar.half_factor,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar.half_factor) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar.half_factor.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar.HalfFactor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => (1-2*s^2)*(s^2+2*s-1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar.HalfFactor
