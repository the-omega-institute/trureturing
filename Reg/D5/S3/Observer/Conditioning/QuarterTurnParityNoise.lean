import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.QuarterTurnParityNoise
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.QuarterTurnParityNoise
open _root_.D5.S3.Observer.Conditioning.QuarterTurnParityNoise
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit


abbrev cubeSignature := SingleDependentReadout.signature Unit (fun _ => Preparation) (fun _ => ℕ)
def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 36) (fun e => nomatch e)

private theorem depends : ObservationalDependence cubeSignature measured := by
  intro _
  let a := quarterFit (1/4) 0
  let b := quarterFit (1/5) 0
  have aEnough := (parity_noise_threshold a (by norm_num [a,quarterFit])
    (by norm_num [a,quarterFit]) (by exact le_rfl)).2 (by norm_num [a,quarterFit])
  have bNeeds := (parity_noise_threshold b le_rfl (by norm_num [b,quarterFit]) (by exact le_rfl)).1
  refine ⟨(), a, b, ?_⟩
  change observed a ≠ observed b
  intro eq
  have yes : 36 ≤ observed b := by rw [← eq]; exact aEnough
  have bad := bNeeds yes
  norm_num [b,quarterFit] at bad

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ (p : Preparation), 1/5 ≤ p.x → p.x ≤ 2/7 → 0 ≤ p.radius →
    thresholdLaw (observer.readout () ()) p

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro law
  let b := quarterFit (1/5) 0
  have wrong := (law b le_rfl (by norm_num [b,quarterFit]) (by exact le_rfl)).1 (by decide)
  norm_num [b,quarterFit] at wrong

def registrationEvidence : Registration cubeArena (type_of% (@parity_noise_threshold)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@parity_noise_threshold, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@parity_noise_threshold) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.QuarterTurnParityNoise.parity_noise_threshold.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.QuarterTurnParityNoise.registrationEvidence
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
    owner := `D5.S3.Observer.Conditioning.QuarterTurnParityNoise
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

abbrev responseArena : Arena where
  signature := cubeSignature
  Law observer := ∀ p, quarterResponseLaw (observer.readout () ()) p

private theorem response_erased_fails : ¬responseArena.Law erased := by
  intro law
  let p := quarterFit 0 (-1)
  have invalid := law p
  change (36 : ℕ) = (if layerRadius 0 ≤ -1 then 36 else 0) +
    (if remainingRadius 0 ≤ -1 then 28 else 0) at invalid
  have h : ¬ layerRadius 0 ≤ -1 := not_le.mpr (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (norm_nonneg _))
  have k : ¬ remainingRadius 0 ≤ -1 := by
    exact not_le.mpr (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (norm_nonneg _))
  simp [h,k] at invalid

def responseEvidence : Registration responseArena (type_of% (@quarter_fit_response)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@quarter_fit_response, erased, response_erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity responseArena.Law measured erased response_erased_fails
  dependence := depends

def responseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quarter_fit_response) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.QuarterTurnParityNoise.quarter_fit_response.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.QuarterTurnParityNoise.responseEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨responseArena⟩
  objectArena := .source ⟨responseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source responseArena ⟨responseEvidence⟩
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
    owner := `D5.S3.Observer.Conditioning.QuarterTurnParityNoise
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.QuarterTurnParityNoise
