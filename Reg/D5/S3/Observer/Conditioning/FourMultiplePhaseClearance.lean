import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.FourMultiplePhaseClearance
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.FourMultiplePhaseClearance
open _root_.D5.S3.Observer.Conditioning.FourMultiplePhaseClearance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev scanSignature := SingleDependentReadout.signature Unit (fun _ => Scan) (fun _ => ℝ)
def measured : Realization scanSignature :=
  realize scanSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization scanSignature :=
  realize scanSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem at_zero : observed ⟨0,0⟩ = 1 := by
  rw [(clearance_volume _).1]
  norm_num

private theorem at_one : observed ⟨0,1⟩ = 0 := by
  rw [(clearance_volume _).1]
  norm_num

private theorem depends : ObservationalDependence scanSignature measured := by
  intro _
  refine ⟨(),(⟨0,0⟩ : Scan),(⟨0,1⟩ : Scan),?_⟩
  change observed ⟨0,0⟩ ≠ observed ⟨0,1⟩
  rw [at_zero,at_one]
  norm_num

abbrev scanArena : Arena where
  signature := scanSignature
  Law observer := ∀ (s : Scan), observer.readout () () s =
    2*(max ((1-5*(s.tolerance:ℝ))/4-s.displacement) 0 +
       max ((1-7*(s.tolerance:ℝ))/12-s.displacement) 0 +
       max ((1-5*(s.tolerance:ℝ))/6-s.displacement) 0) ∧
    MeasureTheory.volume.real (surviving s.tolerance) =
    5/6 * max (1-5*(s.tolerance:ℝ)) 0 + 1/6 * max (1-7*(s.tolerance:ℝ)) 0

private theorem erased_fails : ¬scanArena.Law erased := by
  intro law
  have bad := (law ⟨0,0⟩).1
  change (0 : ℝ) = 2*(max ((1-5*(0:ℝ))/4-0) 0 + max ((1-7*(0:ℝ))/12-0) 0 + max ((1-5*(0:ℝ))/6-0) 0) at bad
  norm_num at bad

def registrationEvidence : Registration scanArena (type_of% (@clearance_volume)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@clearance_volume, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity scanArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clearance_volume) (Realization scanSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.FourMultiplePhaseClearance.clearance_volume.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.FourMultiplePhaseClearance.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨scanArena⟩
  objectArena := .source ⟨scanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scanArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scanSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the measured length of the starting phases whose whole forward sweep passes.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.FourMultiplePhaseClearance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.FourMultiplePhaseClearance
