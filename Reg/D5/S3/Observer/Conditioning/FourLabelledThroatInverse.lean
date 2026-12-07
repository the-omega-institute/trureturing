import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.FourLabelledThroatInverse
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.FourLabelledThroatInverse
open _root_.D5.S3.Observer.Conditioning.FourLabelledThroatInverse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev chordSignature := SingleDependentReadout.signature Unit (fun _ => (ℝ × ℝ) × (ℝ × ℝ)) (fun _ => ℝ)
def measured : Realization chordSignature :=
  realize chordSignature (fun _ _ p => fourSecant p) (fun e => nomatch e)
def erased : Realization chordSignature :=
  realize chordSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence chordSignature measured := by
  intro _
  refine ⟨(),((1,0),(0,1)),((0,1),(0,1)),?_⟩
  change fourSecant ((1,0),(0,1)) ≠ fourSecant ((0,1),(0,1))
  norm_num [fourSecant,rotated,_root_.D5.S3.Observer.Conditioning.LabelledThroatAntipodes.secant,
    _root_.D5.S3.Observer.Conditioning.LabelledThroatAntipodes.gap,
    _root_.D5.S3.Observer.Conditioning.LabelledThroatAntipodes.port]

abbrev chordArena : Arena where
  signature := chordSignature
  Law observer := ∀ z : (ℝ × ℝ) × (ℝ × ℝ), z.1.1^2+z.1.2^2=1 → z.2.1^2+z.2.2^2=1 →
    0≤z.2.1 → 0<z.2.2 → 70/Real.sqrt 4581161 ≤ observer.readout () () z ∧
      ∃ p : ℝ × ℝ, p.1^2+p.2^2=1 ∧ fourSecant (p,(0,1))=70/Real.sqrt 4581161

private theorem erased_fails : ¬chordArena.Law erased := by
  intro law
  have bad := (law ((1,0),(0,1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  change (70:ℝ)/Real.sqrt 4581161 ≤ 0 at bad
  exact (not_le_of_gt (by positivity : (0:ℝ)<70/Real.sqrt 4581161)) bad

def registrationEvidence : Registration chordArena (type_of% (@sharp_four_output_floor)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_four_output_floor, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity chordArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_four_output_floor) (Realization chordSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.FourLabelledThroatInverse.sharp_four_output_floor.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.FourLabelledThroatInverse.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨chordArena⟩
  objectArena := .source ⟨chordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chordArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chordSignature (fun _ _ p => fourSecant p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the maximum of the four measured secants on the supplied chord.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.FourLabelledThroatInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.FourLabelledThroatInverse
