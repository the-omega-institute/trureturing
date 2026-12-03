import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.NoisyIntensityGrid
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.NoisyIntensityGrid
open _root_.D5.S3.Observer.Conditioning.NoisyIntensityGrid
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev intensitySignature := SingleDependentReadout.signature Unit (fun _ => Probe) (fun _ => ℝ)
def measured : Realization intensitySignature :=
  realize intensitySignature (fun _ _ p => discrepancy p) (fun e => nomatch e)
def erased : Realization intensitySignature :=
  realize intensitySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence intensitySignature measured := by
  intro _
  refine ⟨(),⟨0,0,0,0⟩,⟨0,0,1/2,0⟩,?_⟩
  change discrepancy ⟨0,0,0,0⟩ ≠ discrepancy ⟨0,0,1/2,0⟩
  norm_num [discrepancy,←div_eq_mul_inv]
  rw [show Real.pi*(1/2)=Real.pi/2 by ring,Real.sin_pi_div_two]
  norm_num

abbrev intensityArena : Arena where
  signature := intensitySignature
  Law observer := ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ k : ℕ,
    obstructionLaw τ k (observer.readout () ())

private theorem erased_fails : ¬intensityArena.Law erased := by
  intro law
  obtain ⟨_,full,_⟩ := law (1/2) (by norm_num) (by norm_num) 0
  obtain ⟨_,bad⟩ := full (0,0)
  exact (by norm_num : ¬(1/2 < (0:ℝ))) bad

def registrationEvidence : Registration intensityArena (type_of% (@noisy_grid_obstruction)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@noisy_grid_obstruction, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity intensityArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@noisy_grid_obstruction) (Realization intensitySignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.NoisyIntensityGrid.noisy_grid_obstruction.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.NoisyIntensityGrid.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨intensityArena⟩
  objectArena := .source ⟨intensityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source intensityArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intensitySignature (fun _ _ p => discrepancy p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the physically observed intensity discrepancy at one installed address.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.NoisyIntensityGrid
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.NoisyIntensityGrid
