import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.LabelledThroatAntipodes
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.LabelledThroatAntipodes
open _root_.D5.S3.Observer.Conditioning.LabelledThroatAntipodes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev chordSignature := SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)
def measured : Realization chordSignature :=
  realize chordSignature (fun _ _ p => atAntipodes p) (fun e => nomatch e)
def erased : Realization chordSignature :=
  realize chordSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence chordSignature measured := by
  intro _
  refine ⟨(),(0,1),(3/5,4/5),?_⟩
  change atAntipodes (0,1) ≠ atAntipodes (3/5,4/5)
  norm_num [atAntipodes,secant,gap,port]

abbrev chordArena : Arena where
  signature := chordSignature
  Law observer := ∀ (p : ℝ × ℝ) (x s : ℝ), p.1^2+p.2^2=1 → x^2+s^2=1 →
    0≤x → 0<s → atAntipodes p ≤ secant p.1 p.2 x s ∧
      observer.readout () () p = 240 * |p.2| * |p.1|/(900+256*p.1^2)

private theorem erased_fails : ¬ chordArena.Law erased := by
  intro law
  have bad := (law (3/5,4/5) 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  change (0:ℝ)=240 * |(4/5:ℝ)| * |(3/5:ℝ)| / (900+256*(3/5:ℝ)^2) at bad
  norm_num at bad

def registrationEvidence : Registration chordArena (type_of% (@same_midpoint_minimum)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@same_midpoint_minimum, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity chordArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@same_midpoint_minimum) (Realization chordSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.LabelledThroatAntipodes.same_midpoint_minimum.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.LabelledThroatAntipodes.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨chordArena⟩
  objectArena := .source ⟨chordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chordArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chordSignature (fun _ _ p => atAntipodes p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the antipodal divided difference of the two labelled readings at the fixed midpoint.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.LabelledThroatAntipodes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.LabelledThroatAntipodes
