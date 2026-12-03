import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SharpCalibratedAntipodes
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SharpCalibratedAntipodes
open _root_.D5.S3.Observer.Conditioning.SharpCalibratedAntipodes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev angularSignature := SingleDependentReadout.signature Unit (fun _ => Option ℝ) (fun _ => ℝ)
def measured : Realization angularSignature :=
  realize angularSignature (fun _ _ p => paired p) (fun e => nomatch e)
def erased : Realization angularSignature :=
  realize angularSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence angularSignature measured := by
  intro _
  refine ⟨(),none,some 0,?_⟩
  change paired none ≠ paired (some 0)
  norm_num [paired,response]

abbrev angularArena : Arena where
  signature := angularSignature
  Law observer := ∀ p : Option ℝ, 140/Real.sqrt 4581161 ≤ observer.readout () () p ∧
    (paired p=140/Real.sqrt 4581161 ↔
      p=some ((-6168-3*Real.sqrt 4581161)/2023) ∨ p=some ((-6168+3*Real.sqrt 4581161)/2023))

private theorem erased_fails : ¬angularArena.Law erased := by
  intro law
  have bad := (law none).1
  change (140:ℝ)/Real.sqrt 4581161 ≤ 0 at bad
  exact (not_le_of_gt (by positivity : (0:ℝ)<140/Real.sqrt 4581161)) bad

def registrationEvidence : Registration angularArena (type_of% (@sharp_pair_gap)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_pair_gap, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity angularArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_pair_gap) (Realization angularSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SharpCalibratedAntipodes.sharp_pair_gap.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SharpCalibratedAntipodes.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨angularArena⟩
  objectArena := .source ⟨angularArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angularArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize angularSignature (fun _ _ p => paired p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the larger antipodal gap at the supplied projective chart point.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SharpCalibratedAntipodes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.SharpCalibratedAntipodes
