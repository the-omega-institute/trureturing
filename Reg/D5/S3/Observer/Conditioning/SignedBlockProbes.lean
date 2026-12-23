import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SignedBlockProbes
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SignedBlockProbes
open _root_.D5.S3.Observer.Conditioning.SignedBlockProbes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev blockSignature := SingleDependentReadout.signature Unit (fun _ => Reading) (fun _ => ℤ)
def measured : Realization blockSignature :=
  realize blockSignature (fun _ _ p => read p) (fun e => nomatch e)
def erased : Realization blockSignature :=
  realize blockSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def singleton (block : Fin 3) : Partition 1 := ⟨fun _ => block,fun _ => false⟩

private theorem singleton_read (h : ℤ) (role : Fin 3) :
    read ⟨1,singleton role,fun _ => h⟩ = (if role=0 ∧ h≠0 then -1 else 1) := by
  classical
  simp [_root_.D5.S3.Observer.Conditioning.SignedBlockProbes.read,response,singleton,coherent,active]

private theorem depends : ObservationalDependence blockSignature measured := by
  intro _
  refine ⟨(),⟨1,singleton 0,fun _ => 0⟩,⟨1,singleton 0,fun _ => 1⟩,?_⟩
  change read _ ≠ read _
  rw [singleton_read,singleton_read]
  norm_num

abbrev blockArena : Arena where
  signature := blockSignature
  Law observer := ∀ (n : ℕ) (p q : Partition n), recoveryLaw p q (observer.readout () ())

private theorem erased_fails : ¬blockArena.Law erased := by
  intro law
  have falsity := (law 1 (singleton 0) (singleton 1)).mp (fun _ _ => rfl)
  have same := (falsity.2.2 (0:Fin 1)).mp (by rfl)
  exact (by decide : ¬((1:Fin 3)=0)) same

def registrationEvidence : Registration blockArena (type_of% (@signed_partition_recovery)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@signed_partition_recovery, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity blockArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_partition_recovery) (Realization blockSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SignedBlockProbes.signed_partition_recovery.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SignedBlockProbes.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨blockArena⟩
  objectArena := .source ⟨blockArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source blockArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize blockSignature (fun _ _ p => read p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the signed response of the supplied clock partition at a ternary probe.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SignedBlockProbes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.SignedBlockProbes
