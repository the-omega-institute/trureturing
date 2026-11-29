import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading

/-! Observe the single three-partner reading at an arbitrary base and old depth. -/

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading

private abbrev sig := Reg.Support.UniverseSingleReadout.signature
  (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℚ)

private def ratio : Realization sig :=
  realize sig (fun _ i n => reading i.1 i.2 n) (fun a => nomatch a)
private def constant : Realization sig :=
  realize sig (fun _ _ _ => 965 / 341) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (p t n q u r : ℕ), 2 ≤ p → 0 < n → 2 ≤ q → 0 < r →
    R.readout () ⟨p, t⟩ n = reading q u r → p = q ∧ t = u ∧ n = r

private theorem fails : ¬ arena.Law constant := by
  intro h
  have bad := h 2 0 1 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2 : ℕ) ≠ 3) bad.1

private theorem depends : ObservationalDependence sig ratio := by
  intro role
  refine ⟨⟨3, 0⟩, 1, 2, ?_⟩
  change reading 3 0 1 ≠ reading 3 0 2
  decide +kernel

def family : Registration arena (type_of% @reading_injective) where
  actual := ratio
  bridge := Iff.rfl
  variation := ⟨@reading_injective, constant, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@reading_injective) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading.family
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
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading
