import D5.S3.Quantum.Recovery.Projection.IncidenceReferenceTransport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.Projection.IncidenceReferenceTransport.CrossGain
open _root_.IncidenceReferenceTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev Params := Σ _ : ℝ, ℝ
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ z v => (z.1/z.2)*(v-z.2*z.1)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ u k v : ℝ, k≠0 →
    u*v/k-u^2=V.readout () ⟨u,k⟩ v
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 1 3 (by norm_num)
  change (1:ℝ)*3/1-1^2=0 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨1,1⟩,1,2,?_⟩
  change ((1:ℝ)/1)*(1-1*1)≠(1/1)*(2-1*1)
  norm_num
def family : Registration arena (type_of% @_root_.IncidenceReferenceTransport.cross_gain_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.IncidenceReferenceTransport.cross_gain_factor,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.IncidenceReferenceTransport.cross_gain_factor) (Realization sig) Unit Unit where
  unitName := `IncidenceReferenceTransport.cross_gain_factor.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.IncidenceReferenceTransport.CrossGain.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ z v => (z.1/z.2)*(v-z.2*z.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.IncidenceReferenceTransport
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
end Reg.D5.S3.Quantum.Recovery.Projection.IncidenceReferenceTransport.CrossGain
