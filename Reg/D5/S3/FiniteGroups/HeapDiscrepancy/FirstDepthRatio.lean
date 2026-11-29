import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio

/-! Change the exponent observed by the rational first-depth carry reading. -/

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio

private abbrev sig := Reg.Support.UniverseSingleReadout.signature ℤ (fun _ => ℕ) (fun _ => ℚ)

private def ratio : Realization sig := realize sig (fun _ p k => reading p k) (fun a => nomatch a)
private def constant : Realization sig :=
  realize sig (fun _ _ _ => reading 2 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {p q : ℤ} {k l : ℕ}, 2 ≤ p → 2 ≤ q → 0 < k → 0 < l →
    R.readout () p k = reading q l → p = q ∧ k = l

private theorem fails : ¬ arena.Law constant := by
  intro h
  have impossible := @h 2 2 2 1 (by decide) (by decide) (by decide) (by decide) rfl
  exact (by decide : (2 : ℕ) ≠ 1) impossible.2

private theorem depends : ObservationalDependence sig ratio := by
  intro role
  refine ⟨3, 1, 2, ?_⟩
  change reading 3 1 ≠ reading 3 2
  exact fun h => (by decide : (1 : ℕ) ≠ 2)
    (reading_injective (by decide) (by decide) (by decide) (by decide) h).2

def family : Registration arena (type_of% @reading_injective) where
  actual := ratio
  bridge := Iff.rfl
  variation := ⟨@reading_injective, constant, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@reading_injective) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig ratio.readout ratio.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio
