import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone.SchmidtTangent
open _root_.IncidenceRecoveryCone
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev Params := Σ _ : ℝ, Σ _ : ℝ, ℝ
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ w z => w.1*w.2.1*(w.2.2-z)^2/
    ((w.1+w.2.1*z)^2*(w.1+w.2.1*w.2.2))) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ t b x z : ℝ, 0<t → 0≤b → 0≤x → 0≤z →
    z/(t+b*z)+t/(t+b*z)^2*(x-z)-x/(t+b*x)=V.readout () ⟨t,b,x⟩ z
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change (0:ℝ)/(1+1*0)+1/(1+1*0)^2*(1-0)-1/(1+1*1)=0 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨1,1,1⟩,0,1,?_⟩
  change (1:ℝ)*1*(1-0)^2/((1+1*0)^2*(1+1*1))≠1*1*(1-1)^2/((1+1*1)^2*(1+1*1))
  norm_num
def family : Registration arena (type_of% @_root_.IncidenceRecoveryCone.schmidt_tangent_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.IncidenceRecoveryCone.schmidt_tangent_identity,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.IncidenceRecoveryCone.schmidt_tangent_identity) (Realization sig) Unit Unit where
  unitName := `IncidenceRecoveryCone.schmidt_tangent_identity.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone.SchmidtTangent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ w z => w.1*w.2.1*(w.2.2-z)^2/
    ((w.1+w.2.1*z)^2*(w.1+w.2.1*w.2.2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone.SchmidtTangent
