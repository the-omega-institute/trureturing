import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.TwoFrameAngleDesign
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.TwoFrameAngleDesign
open _root_.D5.S3.Observer.Conditioning.TwoFrameAngleDesign
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev angularSignature := SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)
def measured : Realization angularSignature :=
  realize angularSignature (fun _ _ p => reading p) (fun e => nomatch e)
def erased : Realization angularSignature :=
  realize angularSignature (fun _ _ _ => gain (Real.pi-angle)-1) (fun e => nomatch e)

private theorem depends : ObservationalDependence angularSignature measured := by
  intro _
  refine ⟨(),(0,0),(0,Real.pi/2),?_⟩
  change reading (0,0)≠reading (0,Real.pi/2)
  norm_num [reading,gain]

abbrev angularArena : Arena where
  signature := angularSignature
  Law observer := ∀ d : ℝ, 0≤d → d≤Real.pi →
    ((∀ q : ℝ, -Real.pi≤q → q≤Real.pi → gain (Real.pi-angle)≤observer.readout () () (d,q)) ↔
      d=2*angle) ∧ reading (2*angle,Real.pi-angle)=gain (Real.pi-angle)

private theorem erased_fails : ¬angularArena.Law erased := by
  intro law
  have a₀ : 0≤angle := Real.arccos_nonneg _
  have left : 0<(-32+Real.sqrt (32^2+4*514*257))/1028 := by
    have bound : (32:ℝ)<Real.sqrt (32^2+4*514*257) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact div_pos (by simpa only [sub_eq_add_neg,add_comm] using sub_pos.mpr bound) (by norm_num)
  have aπ : angle<Real.pi/2 := Real.arccos_lt_pi_div_two.mpr left
  have impossible := ((law (2*angle) (by linarith) (by linarith)).1.mpr rfl) 0
    (by linarith [Real.pi_pos]) Real.pi_pos.le
  change gain (Real.pi-angle)≤gain (Real.pi-angle)-1 at impossible
  linarith

def registrationEvidence : Registration angularArena (type_of% (@unique_frame_threshold)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@unique_frame_threshold, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity angularArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unique_frame_threshold) (Realization angularSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.TwoFrameAngleDesign.unique_frame_threshold.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.TwoFrameAngleDesign.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨angularArena⟩
  objectArena := .source ⟨angularArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angularArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize angularSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the larger of the two observed raw antipodal gains at the supplied displacement and state.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.TwoFrameAngleDesign
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","arg","body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.TwoFrameAngleDesign
