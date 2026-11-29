import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios

/-! Observe the one-partner ratio at fixed base and depth. A constant replacement confuses two parameter pairs with the same two-partner ratio. -/

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios

private abbrev sig := Reg.Support.UniverseSingleReadout.signature
  (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℚ)

private def ratio : Realization sig :=
  realize sig (fun _ i n => onePartner i.1 i.2 n) (fun a => nomatch a)
private def constant : Realization sig :=
  realize sig (fun _ _ _ => onePartner 3 0 9) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (p : ℕ), 2 ≤ p → ∀ (t n u r : ℕ), 0 < n → 0 < r →
    R.readout () ⟨p,t⟩ n = onePartner p u r →
    twoPartner p t n = twoPartner p u r → t = u ∧ n = r

private theorem fails : ¬ arena.Law constant := by
  intro h
  have bad := h 3 (by decide) 1 11 0 9 (by decide) (by decide) rfl (by decide +kernel)
  exact (by decide : (1 : ℕ) ≠ 0) bad.1

private theorem depends : ObservationalDependence sig ratio := by
  intro role
  refine ⟨⟨3, 0⟩, 1, 2, ?_⟩
  change onePartner 3 0 1 ≠ onePartner 3 0 2
  decide +kernel

def family : Registration arena (type_of% @readings_injective) where
  actual := ratio
  bridge := Iff.rfl
  variation := ⟨@readings_injective, constant, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@readings_injective) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios.family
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
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.AdjacentDepthRatios
