import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion
open _root_.D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev groupSignature := SingleDependentReadout.signature ℕ Signals (fun _ => ℝ → ℕ)
def measured : Realization groupSignature :=
  realize groupSignature (fun _ _ w => badCount w) (fun e => nomatch e)
def erased : Realization groupSignature :=
  realize groupSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def equalPair : Signals 1 := (fun _ => (0,0),fun _ => (0,0))
private def distinctPair : Signals 1 := (fun _ => (0,0),fun _ => (1,0))

private theorem equal_count : badCount equalPair 0=0 := by
  norm_num [badCount,equalPair,gap]
private theorem distinct_count : badCount distinctPair 0=1 := by
  norm_num [badCount,distinctPair,gap]

private theorem depends : ObservationalDependence groupSignature measured := by
  intro _
  refine ⟨1,equalPair,distinctPair,?_⟩
  change badCount equalPair ≠ badCount distinctPair
  intro eq
  have h := congrFun eq 0
  rw [equal_count,distinct_count] at h
  omega

abbrev groupArena : Arena where
  signature := groupSignature
  Law observer := ∀ {n : ℕ} (w : Signals n) (ε : ℝ) (f e : ℕ), 0≤ε →
    (common w ε f e ↔ observer.readout () n w ε ≤ e+2*f)

private theorem erased_fails : ¬groupArena.Law erased := by
  intro law
  have forged := (law distinctPair 0 0 0 (le_refl 0)).mpr (by decide)
  have impossible := (common_iff_count distinctPair 0 0 0 (le_refl 0)).mp forged
  rw [distinct_count] at impossible
  omega

def registrationEvidence : Registration groupArena (type_of% (@common_iff_count)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@common_iff_count, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity groupArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_iff_count) (Realization groupSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion.common_iff_count.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨groupArena⟩
  objectArena := .source ⟨groupArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source groupArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize groupSignature (fun _ _ w => badCount w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the over-threshold group count as a function of the normal noise radius.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg","fn","arg","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion
