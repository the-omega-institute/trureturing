import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.HalfTurnParityAntichains
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains
open _root_.D5.S3.Observer.Conditioning.HalfTurnParityAntichains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit


abbrev cubeSignature := SingleDependentReadout.signature Unit (fun _ => Preparation) (fun _ => ℕ)
def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 36) (fun e => nomatch e)

private theorem depends : ObservationalDependence cubeSignature measured := by
  intro _
  let a := thirdFit 0 0
  let b := thirdFit (1/16) 0
  have aEnough := (half_turn_noise_threshold a (by norm_num [a,thirdFit])
    (by norm_num [a,thirdFit]) (by exact le_rfl)).1 (by norm_num [a,thirdFit]) |>.2 (by norm_num [a,thirdFit])
  have bNeeds := (half_turn_noise_threshold b (by norm_num [b,thirdFit]) (by norm_num [b,thirdFit]) (by exact le_rfl)).1 (by norm_num [b,thirdFit]) |>.1
  refine ⟨(), a, b, ?_⟩
  change observed a ≠ observed b
  intro eq
  have yes : 36 ≤ observed b := by rw [← eq]; exact aEnough
  have bad := bNeeds yes
  norm_num [b,thirdFit] at bad

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ (p : Preparation), 0 ≤ p.x → p.x ≤ 1/5 → 0 ≤ p.radius →
    thresholdLaw (observer.readout () ()) p

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro law
  let b := thirdFit (1/16) 0
  have wrong := (law b (by norm_num [b,thirdFit]) (by norm_num [b,thirdFit]) (by exact le_rfl)).1 (by norm_num [b,thirdFit]) |>.1 (by decide)
  norm_num [b,thirdFit] at wrong

def registrationEvidence : Registration cubeArena (type_of% (@half_turn_noise_threshold)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@half_turn_noise_threshold, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@half_turn_noise_threshold) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains.half_turn_noise_threshold.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of measured circle residuals in the supplied closed angular window.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains
