import D5.S3.Arith.AgamaCompleteSubsetCount.Families
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Vary the complete-subset count in the original lower bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.AgamaCompleteSubsetCount.Families

open LeanInformationAudit
open _root_.D5.S3.Arith.AgamaCompleteSubsetCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => completeCount n) (fun e => nomatch e)

private def zeroCount : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, 1 ≤ k → Nat.choose (2 * k - 3) (k - 2) ≤ R.readout () () (4 * k - 1)

private theorem zeroCount_fails : ¬ arena.Law zeroCount := by
  intro law
  have h := law 3 (by decide)
  change 3 ≤ (0 : ℕ) at h
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change completeCount 0 ≠ completeCount 1
  decide

def family : Registration arena (type_of% choose_le_completeCount) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨choose_le_completeCount, zeroCount, zeroCount_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroCount zeroCount_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    choose_le_completeCount (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.AgamaCompleteSubsetCount.choose_le_completeCount.audit
  realizationName := `Reg.D5.S3.Arith.AgamaCompleteSubsetCount.Families.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => completeCount n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.AgamaCompleteSubsetCount.Families
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.AgamaCompleteSubsetCount.Families
