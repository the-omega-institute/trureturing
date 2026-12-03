import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.TwoSignGateImage
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.TwoSignGateImage
open _root_.D5.S3.Observer.Conditioning.TwoSignGateImage
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev firstCoefficient := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization firstCoefficient := realize firstCoefficient (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization firstCoefficient := realize firstCoefficient (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence firstCoefficient measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev gateArena : Arena where
  signature := firstCoefficient
  Law observer := ∀ m a b c : ℝ,
    ((∃ z, admissible z (observer.readout () () a) b c) ↔ body a b c) ∧
    (admissible m a b c ↔ m ∈ Set.Icc (floorOffset a b c) (ceilingOffset a b c)) ∧
    (deterministic m a b c ↔ binaryParameters m a b c)

private theorem erased_fails : ¬ gateArena.Law erased := by
  intro h
  have field := (h 0 1 0 0).1.mp
  have impossible := field ⟨0, by change admissible 0 0 0 0; norm_num [admissible, Set.mem_Icc]⟩
  norm_num [body] at impossible

def registrationEvidence : Registration gateArena (type_of% (@coefficient_body)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@coefficient_body,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity gateArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coefficient_body) (Realization firstCoefficient) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.TwoSignGateImage.coefficient_body.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.TwoSignGateImage.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨gateArena⟩
  objectArena := .source ⟨gateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gateArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize firstCoefficient (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the observed firstCoefficient rate.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.TwoSignGateImage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","fn","arg","arg","body","fn","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.TwoSignGateImage
