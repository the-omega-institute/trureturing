import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
open _root_.D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit


abbrev phaseSignature := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Set ℝ)
def measured : Realization phaseSignature :=
  realize phaseSignature (fun _ _ r => region r) (fun e => nomatch e)
def erased : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem depends : ObservationalDependence phaseSignature measured := by
  intro _
  refine ⟨(),(0:ℝ),(1/56:ℝ),?_⟩
  change region 0 ≠ region (1/56)
  intro eq
  have hits := ((parity_phase_diagram (1/56) (by norm_num) (by norm_num)).1 (1/32)).mpr
    (by norm_num [Set.mem_Icc,bands])
  rw [← eq] at hits
  have absent := ((parity_phase_diagram 0 le_rfl (by norm_num)).1 (1/32)).mp hits
  norm_num [bands] at absent

abbrev phaseArena : Arena where
  signature := phaseSignature
  Law observer := ∀ r : ℝ, 0≤r → r<1/26 → diagramLaw (observer.readout () () r) r

private theorem erased_fails : ¬phaseArena.Law erased := by
  intro h
  have zero := ((h 0 le_rfl (by norm_num)).1 0).mpr (by norm_num [Set.mem_Icc,bands])
  exact zero

def registrationEvidence : Registration phaseArena (type_of% (@parity_phase_diagram)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@parity_phase_diagram, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity phaseArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@parity_phase_diagram) (Realization phaseSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram.parity_phase_diagram.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ _ r => region r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the actual successful phase set at the supplied radius.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
